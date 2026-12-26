"""Compare actual embedded trial literals against generated event sources.

Independent from build_events.py, events.py and the text.gz row files.
This numerical check leaves the formal equality to Aligned.link in Lean.
"""
import argparse
from pathlib import Path
import re

from check_network import literal_blocks

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1]/'Kagome/Certificate/Data'
NORM = {0:6, 2:6, 4:12, 16:12, 8:4, 32:4}


def trial_rows(path):
    body = path.read_text().split('.leaf ⟨[',1)[1].split('⟩',1)[0]
    nums, rest = body.split(']',1)
    words = [int(x.strip(),0) for x in nums.split(',') if x.strip()]
    last, count = [int(x.strip(),0) for x in rest.split(',') if x.strip()]
    for j,word in enumerate(words+[last]):
        for _ in range(count if j == len(words) else 16):
            yield word % 2**125
            word >>= 125
        assert word == 0


def expand(word):
    amplitude = word % 2**20
    if word & 2**20:
        amplitude *= -1
    word >>= 21
    tokens, rings = [], {}
    while word:
        u, word = word % 8192, word >> 13
        label, z = u % 128, u >> 7
        if label:
            p = z//9,z%9-4
            if label < 64:
                assert p not in rings
                rings[p] = label
            tokens.append((label,p))
    assert len(tokens) <= 8
    # Normalize all ring factors first, then cancel the chosen one.
    base = 6**(5-len(rings))
    for label in rings.values():
        base *= NORM.get(label,1)

    def hit(p,side,removed):
        x,y = p
        key = 0
        for j,(label,pos) in reversed(list(enumerate(tokens))):
            if j == removed or (pos == p and label < 64):
                continue
            a,b = pos[0]-x+8,pos[1]-y+12
            assert 0<=a<16 and 0<=b<32
            key = (key<<16) + (a*32+b)*128 + label
        ring = rings.get(p,0)
        factor = (base*6)//NORM.get(ring,1)
        anchor = (x+2)*32 + y+8
        code = key
        for size, digit in [(2**26,factor),(2**21,amplitude+2**20),(256,anchor),(64,ring),(8,side)]:
            assert 0 <= digit < size
            code = code*size+digit
        assert 0 < code < 2**192
        return code

    for j,(label,p) in enumerate(tokens):
        if label < 64:
            yield hit(p,0,None)
        else:
            dx,dy = {64:(1,0),65:(0,1),66:(-1,1)}[label]
            yield hit(p,label-63,j)
            yield hit((p[0]+dx,p[1]+dy),label-60,j)


def verify(tag,root):
    label = tag.capitalize()
    nr = ne = 0
    for i in range(1 if tag=='triangle' else 60):
        actual = (z for z in literal_blocks(root/f'{label}Src{i:02}Data.lean',
                      rf'{tag}EventsPart{i:02}_\d+Codes',192,256) if z)
        for word in trial_rows(DATA/f'{label}{i:02}.lean'):
            nr += 1
            for expected in expand(word):
                ne += 1
                assert expected == next(actual,None), (i,nr,ne,word)
        assert next(actual,None) is None
    assert (nr,ne) == ((10026,40390) if tag=='triangle' else (600000,4009738))
    print(label,nr,'embedded rows matched',ne,'events',flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mobile',type=Path,help='also check default mobile output')
    args = parser.parse_args()
    verify('triangle',HERE.parents[1]/'reflection/generated')
    if args.mobile:
        verify('mobile',args.mobile)
