"""Emit untrusted proposed packed totals for sorted source events.

The Lean proofs independently check every block boundary, group, and atom.
Run with python3 -B generate_groups.py triangle, then mobile.
"""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from itertools import groupby
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from events import rows

W, B = 192, 256
SHIFTS = [224,225,226,227,254,255,256,257,258,285,286,287,288]
INDEX = {d:i for i,d in enumerate(SHIFTS)}
TABLES = [bytes.fromhex(h)[::-1] for h in re.findall(r'=> 0x([0-9a-f]+)', (HERE.parents[1]/'reflection/FastMatrixData.lean').read_text())]
assert len(TABLES) == 13 and all(len(row)==4096 for row in TABLES)


def group_update(es, t):
    records = [(x%8, (x>>3)%64, (x>>9)%256, ((x>>17)%2097152)-1048576,
                (x>>38)%67108864) for x in es]
    by_side = [[] for _ in range(7)]
    for s, j, a, c, _ in records:
        by_side[s].append((j,a,c))
    for s,j,a,c,f in records:
        for ch,ys in ((s,by_side[0]), (s+6,by_side[s]) if s else (0,())):
            row = TABLES[ch]
            for k,b,d in ys:
                z = row[64*j+k]-128
                if z:
                    v = z*c*d*f
                    slot = INDEX.get(a+256-b,13)
                    lane = 0 if slot == 13 else 1+2*(13*ch+slot)+(v<0)
                    assert abs(v) < 1<<80
                    t[lane] += abs(v)


def number(t):
    assert all(x < 1<<128 for x in t.values())
    return sum(v << (128*i) for i,v in t.items())


@dataclass
class Part:
    i: int
    j: int
    l: int
    h: int
    p: int
    ns: list
    ref: str


def pieces(tag, stream):
    accum, ns = defaultdict(int), []
    key = lambda x:x >> 64
    b = ((len(stream)+B-1)//B)*B
    todo = []
    lo = start = pos = 0
    for k, group in groupby(stream, key=key):
        es = list(group)
        if pos//B > start//B and pos//B < (b//B)-1:
            todo.append(Part(start,pos,lo,k,number(accum),ns,tag+'Seg'+str(len(todo))))
            start, lo = pos, k
            accum, ns = defaultdict(int), []
        group_update(es,accum)
        assert 0 < len(es) <= 255
        ns.append(len(es))
        pos += len(es)
    assert pos == len(stream)
    todo.append(Part(start,b,lo,1<<128,number(accum),ns,tag+'Seg'+str(len(todo))))
    return todo


def header(*modules):
    return ''.join(f'import {m}\n' for m in modules)+'''
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Fast

'''


def generate(tag, size=None, abbreviated=False):
    target = HERE.parents[1]
    label=tag.capitalize()
    xs=sorted(x for row in rows(tag,base=target) for x in row)
    assert 0 < len(xs) < 2**24 and xs[-1] < 2**W
    power = size or 1<<(len(xs)-1).bit_length()
    assert power >= len(xs) and power % B == 0
    ps = pieces(tag, xs)
    end = ps[-1].j
    nblocks = end//B
    print(tag, len(xs), 'events',sum(len(t.ns) for t in ps),'groups',len(ps),'segments',flush=True)
    assert nblocks > 1
    total = sum(t.p for t in ps)
    assert total % (1<<128) == 0
    assert total.bit_length() < 128 * 339
    def name(i):
        return tag+'Lit'+str(i)

    def typ(t):
        i,j=t.i//B,min(t.j//B,nblocks-1)
        assert 0 <= i < j < nblocks
        mid = '['+','.join(map(name,range(i+1,j)))+']'
        return f'{t.i%B} {t.j-j*B} {name(i)} {name(j)} {mid} {t.l} {t.h} {t.ref}P'
    full = HERE.parents[1]/'reflection/generated'/(label+'Grouped.lean')
    preview = HERE.parents[1]/'reflection/generated'/(label+'Sample.lean')
    with full.open('w') as f,preview.open('w') as sm:
        print(header('Deliver','GroupSegments',label+'Dst'),file=f)
        print(header('GroupSegments'),file=sm)
        for i in range(nblocks):
            print(f'noncomputable def {name(i)} : Nat := {tag}EventsDstB{i//16}[{i%16}]!',file=f)
        for i in [0,1]:
            v = sum(x<<(W*j) for j,x in enumerate(xs[i*B:(i+1)*B]))
            print(f'noncomputable def {name(i)} : Nat := {v:#x}',file=sm)
        for t in ps:
            n = len(t.ns)-1
            ls = int.from_bytes(bytes(t.ns[:-1]),'little')
            lines=f'''
noncomputable def {t.ref}P : Nat := {t.p:#x}
theorem {t.ref} : Segment {typ(t)} :=
  segment {typ(t)} {n} {ls:#x} (by decide +kernel)
'''
            print(lines,file=f)
            if t is ps[0]:
                print(lines,file=sm)
                print(f'#print axioms {t.ref}\nend Kagome.Certificate.Fast',file=sm)
        count=0
        while len(ps)>1:
            nxt=[]
            for i in range(0,len(ps)-1,2):
                a,b=ps[i:i+2]
                assert a.j==b.i and a.h==b.l
                q=Part(a.i,b.j,a.l,b.h,a.p+b.p,[],tag+'Join'+str(count))
                count+=1
                print(f'''
noncomputable def {q.ref}P : Nat := {a.ref}P + {b.ref}P
theorem {q.ref} : Segment {typ(q)} :=
  {a.ref}.join {b.ref} (by decide +kernel) (by decide +kernel) (by decide +kernel)
''',file=f)
                nxt.append(q)
            if len(ps)%2: nxt.append(ps[-1])
            ps=nxt
        part=ps[0]
        assert part.p==total
        padding=(power-end)//B
        print(f'''
noncomputable def {tag}Total : Nat := {total:#x}
theorem {tag}_grouped :
    let xs := (decodeBlocks 192 256 {tag}EventsDst).filter (· != 0)
    GoodSum (xs.length * xs.length) {tag}Total (pairTotal contrib xs xs) :=
  Segment.deliver {part.ref} {padding} {tag}EventsDst {tag}Total (by rfl) (by decide +kernel)

#print axioms {tag}_grouped
end Kagome.Certificate.Fast
''',file=f)
    print(tag,'wrote',full.name,full.stat().st_size,'bytes',flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tag',choices=['triangle','mobile'])
    parser.add_argument('--size',type=int)
    a=parser.parse_args()
    generate(a.tag,a.size)
