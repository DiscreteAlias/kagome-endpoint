#!/usr/bin/env python3
"""Check the partitioned mobile key route against the unpartitioned input."""
import argparse
from pathlib import Path
from check_mobile import Replay, decls, N, MASK, balanced

W=125
ROWS=WIDTH=64
FULL=(1<<(N*W))-1
STARTS=FULL//((1<<W)-1)
GUARDS=[((W-1)*t, ((1<<t)-1)*(FULL//((1<<(W*t))-1)))
        for t in (128,64,32,16,8,4,2,1)]


def expand(bits):
    if not bits:
        return 0
    assert 0 < bits <= MASK
    for d,m in GUARDS:
        bits=(bits | (bits<<d)) & m
    mask=(bits<<W)-bits
    marks=mask & STARTS
    assert (marks<<W)-marks==mask
    return mask


def internal(x,d,bits):
    assert 0<d<N
    shift=W*d
    m=expand(bits)
    assert not m>>(W*N-shift) and not m & (m>>shift)
    v=(x ^ (x>>shift)) & m
    return x ^ v ^ (v<<shift)


def test(project,parts):
    original=project/'Kagome/Certificate/CanonicalMobileRoute.lean'
    inputs=dict(decls(original.read_text()))
    assert sorted(inputs)==['mobileKeyRouteDst','mobileKeyRouteSrc']
    mid={'A':[],'B':[]}
    actor=Replay(W,WIDTH,expand,internal)
    joined=(parts/'MobileKeyData.lean').read_text()
    for suffix in ('Src','A','B','Dst'):
        names=[f'mobileKeyR{j}{suffix}' for j in range(ROWS)]
        assert f'mobileKeyRoute{suffix} : List Nat := '+balanced(names,' ++ ') in joined
    for i in range(ROWS):
        q=f'mobileKeyR{i}'
        ds=dict(decls((parts/f'MobileKeyData{i}.lean').read_text()))
        for suffix in ('Src','Dst'):
            assert inputs['mobileKeyRoute'+suffix][WIDTH*i:WIDTH*(i+1)]==ds[q+suffix]
        for s in mid:
            mid[s].extend(ds[q+s])
        text=(parts/f'MobileKeyRow{i}.lean').read_text()
        net=text.split(' : Net := ',1)[1].split('theorem',1)[0]
        assert f'certify 125 256 {q}Net {q}A {q}B (by decide +kernel)' in text
        actor.route(net,ds[q+'A'],ds[q+'B'],q)
    print('All 64 key rows matched, with original source and destination literals.',flush=True)
    for side,(name,s) in enumerate([('Src','A'),('Dst','B')]):
        xs=inputs['mobileKeyRoute'+name]
        for j in range(WIDTH):
            q=f'mobileKeyC{side}_{j}'
            text=(parts/f'MobileKeyCol{side}_{j}.lean').read_text()
            net=text.split(' : Net := ',1)[1].split('theorem',1)[0]
            assert (f'certify 125 256 {q}Net (columns 64 64 {j} 1 mobileKeyRoute{name}).flatten\n'
                    f'    (columns 64 64 {j} 1 mobileKeyRoute{s}).flatten (by decide +kernel)') in text
            actor.route(net,xs[j::WIDTH],mid[s][j::WIDTH],q)
    print(f"Matched {actor.grids} networks, {actor.masks:,} expanded masks, "
          f"{actor.swaps:,} key swaps and {N*ROWS*WIDTH:,} key lanes.",flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--project',type=Path,default=Path.cwd())
    cli.add_argument('--parts',type=Path)
    opt=cli.parse_args()
    test(opt.project,opt.parts or opt.project/'.lake/kernel-audit/parts')
