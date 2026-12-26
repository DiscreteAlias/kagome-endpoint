#!/usr/bin/env python3
"""Replay the generated mobile grid in packed arithmetic and check its assembly.

This standalone diagnostic reads Lean source files. It never imports the route
generator, runs generated code or establishes a Lean theorem. The separate
check_sources.py checks the numerical interpretation of each input trial row.
Run from the Lean project root after generating the 64 by 256 mobile grid.
"""
import argparse
from pathlib import Path
import re
import sys

if not __debug__:
    sys.exit("Run without -O to enable consistency checks.")

W, N = 192, 256
ROWS, WIDTH, STRIP = 64, 256, 4
EVENTS = 4_009_738
MASK = (1 << N) - 1
FULL = (1 << (W*N)) - 1
STARTS = FULL // ((1 << W) - 1)
GUARDS = [((W-1)*t, ((1 << t)-1) * (FULL // ((1 << (W*t))-1)))
          for t in (128,64,32,16,8,4,2,1)]


def expand(bits):
    """Spread the compact selectors, then check every expanded mask."""
    if bits == 0:
        return 0
    assert 0 < bits <= MASK
    for distance, guard in GUARDS:
        bits = (bits | (bits << distance)) & guard
    mask = (bits << W) - bits
    marks = mask & STARTS
    assert (marks << W) - marks == mask, "partial lane"
    return mask


def internal(x, d, bits):
    assert 0 < d < N, "bad distance"
    m = expand(bits)
    shift = W*d
    assert not (m >> (W*N-shift)), "swap exceeds block"
    assert not (m & (m >> shift)), "overlapping swaps"
    v = (x ^ (x >> shift)) & m
    return x ^ v ^ (v << shift)


def controls():
    for i in range(N):
        assert expand(1 << i) == ((1 << W)-1) << (W*i)
    assert expand(MASK) == FULL
    for d,m in ((1,3),(4,1 << 252),(1,1 << 256)):
        try:
            internal(0,d,m)
        except AssertionError:
            continue
        raise AssertionError("invalid switch accepted")
    assert internal(17 | (42 << (W*9)), 9, 1) == 42 | (17 << (W*9))


class Replay:
    def __init__(self, w=W, blocks=WIDTH, spread=expand, within=internal):
        self.w, self.blocks, self.spread, self.within = w,blocks,spread,within
        self.masks = self.swaps = self.grids = 0

    def route(self, syntax, blocks, goal, title):
        """Interpret every split, leaf and control in one actual Net definition."""
        tokens = re.findall(r'\.split|\.leaf|0x[0-9a-f]+|[0-9]+|\S',syntax)
        it = iter(tokens)
        data = list(blocks)
        assert len(data) == len(goal) == self.blocks, title

        def cross(pos, count, selectors):
            for j in range(pos, pos+count):
                bits = selectors & MASK
                selectors >>= N
                self.masks += 1
                if bits:
                    self.swaps += bits.bit_count()
                    m = self.spread(bits)
                    v = (data[j] ^ data[j+count]) & m
                    data[j] ^= v
                    data[j+count] ^= v
            assert selectors == 0, (title, "unused cross bits")

        def run(pos, count):
            assert next(it) == '('
            kind = next(it)
            if kind == '.split':
                h = int(next(it))
                assert 2*h == count
                before,after = int(next(it),0),int(next(it),0)
                cross(pos,h,before)
                run(pos,h)
                run(pos+h,h)
                cross(pos,h,after)
            else:
                assert kind == '.leaf' and count == 1
                assert next(it) == '['
                token=next(it)
                while token != ']':
                    assert token == '('
                    d=int(next(it))
                    assert next(it)==','
                    bits=int(next(it),0)
                    assert next(it)==')'
                    data[pos]=self.within(data[pos],d,bits)
                    self.swaps += bits.bit_count()
                    self.masks += 1
                    token=next(it)
                    if token==',':
                        token=next(it)
            assert next(it) == ')'

        run(0,len(data))
        assert next(it,None) is None
        for j,(x,y) in enumerate(zip(data,goal)):
            assert x==y, (title, "block",j,"lane", (((x^y)&-(x^y)).bit_length()-1)//self.w)
        self.grids += 1


def decls(text):
    return [(name,[int(x.strip(),0) for x in content.split(',') if x.strip()])
            for name,content in re.findall(
                r'noncomputable def (\w+) : List Nat := \[([^\]]*)\]',text)]


def balanced(names, op):
    if len(names) == 1:
        return names[0]
    cut = 1 << ((len(names)-1).bit_length()-1)
    return '('+balanced(names[:cut],op)+op+balanced(names[cut:],op)+')'


def lanes(data):
    for packed in data:
        raw=packed.to_bytes(N*24, 'little')
        for j in range(0,len(raw),24):
            yield int.from_bytes(raw[j:j+24],'little')


def body(text):
    return ' '.join(text.split('namespace Kagome.Certificate.Fast',1)[1]
                        .split('end Kagome.Certificate.Fast')[0].split())


def check_plan(gen):
    plan = (gen/'Mobile.modules').read_text().splitlines()
    assert len(set(plan)) == len(plan)
    have = set()
    for name in plan:
        path=gen/(name+'.lean')
        with path.open() as fp:
            for line in fp:
                if not line.startswith('import '):
                    break
                dep = line.split()[1]
                if dep.startswith('Mobile'):
                    assert dep in have,(name,dep)
        have.add(name)
    assert plan[-1]=='MobileEvents'
    print(f"Dependency order checked for {len(plan):,} generated modules.",flush=True)


def source(gen,project):
    wrapper=body((gen/'MobileSrc.lean').read_text())
    fn='Quick.solve' if 'Quick.source Evaluated.mobile_rows.valid' in wrapper else 'Kagome.Certificate.Fast.codes'
    src=[]
    leaves=[]
    proof=[]
    nodes={}
    for i in range(60):
        part=f'MobileSrc{i:02}'
        data=(gen/(part+'Data.lean')).read_text()
        text=(gen/(part+'.lean')).read_text()
        rows=(project/f'Kagome/Certificate/Data/Mobile{i:02}.lean').read_text()
        actual=rows.split('.leaf ⟨[',1)[1].split('⟩',1)[0]
        nums,extra=actual.split(']',1)
        assert [int(q.strip(),0) for q in extra.split(',') if q.strip()] == [0,0]
        raw=[int(q.strip(),0) for q in nums.split(',') if q.strip()]
        ws=decls(text)
        cs=decls(data)
        assert len(ws)==len(cs)>0
        assert [a for _,xs in ws for a in xs] == raw and len(raw)==625
        chunks,checks=[],[]
        for j,((words,full),(codes,blocks)) in enumerate(zip(ws,cs)):
            p=f'mobileEventsPart{i:02}_{j}'
            assert (words,codes)==(p+'Words',p+'Codes')
            assert (f'theorem {p}Ok : Aligned 192 256 ({fn}) '
                    f'{words} 0 0x0 {codes} :=\n  aligned _ _ _ _ _ _ _ (by decide +kernel)') in text
            assert full and blocks and max(blocks) <= FULL
            src.extend(blocks)
            chunks.append(codes)
            checks.append(p+'Ok')
        ref=f'mobileEventsLeaf{i:02}'
        assert f'{ref}Ok : Linked 192 256 ({fn}) Packed.mobile{i:02} {ref}Codes :=' in text
        assert f'{ref}Codes : List Nat := '+balanced(chunks,' ++ ') in data
        assert f'Aligned.link Packed.mobile{i:02} '+balanced(checks,'.join ')+' (by rfl)' in text
        leaves.append(ref+'Codes')
        proof.append(ref+'Ok')
        nodes[f'mobile{i:02}']=ref+'Ok'
    tree=(project/'Kagome/Certificate/Data/Mobile.lean').read_text()
    for q,l,r in re.findall(r'def (\w+) : Tree := \.append (\w+) (\w+)',tree):
        nodes[q]=f'({nodes[l]}.join {nodes[r]})'
    top=re.search(r'def mobile : Tree := (\w+)',tree)[1]
    assert nodes[top]==balanced(proof,'.join ')
    pad=WIDTH*ROWS-len(src)
    assert pad>=0
    data=body((gen/'MobileSrcData.lean').read_text())
    assert data==('noncomputable def mobileEventsSrc : List Nat := '+
                  balanced(leaves,' ++ ')+f' ++ List.replicate {pad} 0')
    assert 'Linked.finish '+nodes[top]+f' {pad}' in body((gen/'MobileSrc.lean').read_text())
    print(f"Source order and all 600,000 embedded trial rows matched. Added {pad} zero blocks.",flush=True)
    return src+[0]*pad


def destination(gen):
    dest=[]
    names=[]
    for i in range(ROWS):
        ds=decls((gen/f'MobileDstChunk{i}.lean').read_text())
        assert len(ds)==16
        for key,xs in ds:
            assert key==f'mobileEventsDstB{len(names)}' and len(xs)==16
            names.append(key)
            dest.extend(xs)
    assert body((gen/'MobileDst.lean').read_text())==(
        'noncomputable def mobileEventsDst : List Nat := '+balanced(names,' ++ '))
    prev=0
    for i,x in enumerate(lanes(dest)):
        assert (0 < x and prev<=x) if i<EVENTS else x==0, i
        prev=x
    assert len(dest)==ROWS*WIDTH
    print(f"Destination is sorted. Checked {EVENTS:,} events and {ROWS*WIDTH*N-EVENTS:,} trailing zeros.",flush=True)
    return dest


def replay(project,gen):
    controls()
    check_plan(gen)
    actor=Replay()
    middle=[[],[]]
    names=[[],[]]
    oks=[]
    for row in range(ROWS):
        q=f'mobileEventsRow{row}'
        data=decls((gen/f'MobileGridData{row}.lean').read_text())
        assert len(data)==2
        for side,(ref,blocks) in enumerate(data):
            assert ref==q+'AB'[side] and len(blocks)==WIDTH and max(blocks)<=FULL
            names[side].append(ref)
            middle[side].extend(blocks)
        text=(gen/f'MobileGridRow{row}.lean').read_text()
        head,net=text.split(' : Net := ',1)
        assert head.endswith('noncomputable def '+q+'Net')
        route,tail=net.split('theorem ',1)
        assert ' '.join(tail.split())==(
            f'{q}Ok : RowPerm 192 256 {q}A {q}B := '
            f'certify 192 256 {q}Net {q}A {q}B (by decide +kernel) end Kagome.Certificate.Fast')
        actor.route(route, data[0][1], data[1][1], q)
        oks.append(q+'Ok')
        if (row+1)%16==0:
            print(f"Matched {row+1} complete rows.",flush=True)
    mid=body((gen/'MobileMid.lean').read_text())
    net=body((gen/'MobileNetwork.lean').read_text())
    assert ('theorem mobileEventsMiddle : (decodeBlocks 192 256 mobileEventsMiddleA).Perm '
            '(decodeBlocks 192 256 mobileEventsMiddleB) := '+balanced(oks,'.join ')) in net
    for side in range(2):
        centre='mobileEventsMiddle'+'AB'[side]
        original='mobileEvents'+('Src','Dst')[side]
        assert centre+' : List Nat := '+balanced(names[side],' ++ ') in mid
        initial=source(gen,project) if side==0 else destination(gen)
        oks=[]
        for col in range(ROWS):
            q=f'mobileEventsC{side}_{col}'
            off=col*STRIP
            args=f'64 256 {off} 4'
            text=(gen/f'MobileGridCol{side}_{col}.lean').read_text()
            head,tail=text.split(' : Net := ',1)
            assert head.endswith(f'noncomputable def {q}In := columns {args} {original}\n'
                                 f'noncomputable def {q}Out := columns {args} {centre}\n'
                                 f'noncomputable def {q}Net')
            syntax,proof=tail.split('theorem ',1)
            assert ' '.join(proof.split())==(
                f'{q}Ok : ColumnPerm 192 256 {args} {original} {centre} := '
                f'certify 192 256 {q}Net {q}In.flatten {q}Out.flatten '
                '(by decide +kernel) end Kagome.Certificate.Fast')

            def slice_columns(xs):
                return [xs[r*WIDTH+j] for r in range(ROWS) for j in range(off,off+STRIP)]

            actor.route(syntax,slice_columns(initial),slice_columns(middle[side]),q)
            oks.append(q+'Ok')
        assert (f'theorem mobileEventsC{side}Layer : (decodeBlocks 192 256 {original}).Perm '
                f'(decodeBlocks 192 256 {centre}) := ColumnPerm.finish '+
                balanced(oks,'.join ')+' (by decide +kernel) (by decide +kernel)') in net
        print(f"Matched all 64 column strips from {original} to {centre}.",flush=True)
        del initial
        middle[side].clear()
    assert net.endswith('mobileEventsC0Layer.trans (mobileEventsMiddle.trans mobileEventsC1Layer.symm)')
    whole=body((gen/'MobileEvents.lean').read_text())
    assert ('rw [mobileEventsAligned] exact mobileEventsPerm.filter (· != 0)') in whole
    print(f"Matched {actor.grids} networks, {actor.masks:,} expanded masks, "
          f"{actor.swaps:,} lane swaps and {N*ROWS*WIDTH:,} destination lanes.",flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project',type=Path,default=Path.cwd())
    parser.add_argument('--generated',type=Path)
    args=parser.parse_args()
    replay(args.project,args.generated or args.project/'reflection/generated')
