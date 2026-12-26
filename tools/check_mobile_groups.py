#!/usr/bin/env python3
"""Check every mobile Segment and join against its sorted Lean destination.

This supplementary Python check is independent of the group generator. It
reads the original packed matrix and displacement literals, performs the
ordered sums and checks all proposed lengths, addends, boundaries and totals.
Only Lean can prove that the finite result implies the endpoint theorem.
"""
import argparse
from itertools import groupby
from pathlib import Path
import re

from check_mobile import destination, lanes, N, EVENTS

SEGMENT = re.compile(
    r'theorem (mobile(?:Seg|Join)\d+) : Segment '
    r'(\d+) (\d+) mobileLit(\d+) mobileLit(\d+) '
    r'\[([^\]]*)\] (\d+) (\d+) (\w+)P :=')


def terms(project):
    ref=project/'reflection'
    matrix=(ref/'FastMatrixData.lean').read_text()
    data=[int(h,16).to_bytes(4096,'little') for h in re.findall(r'=> 0x([0-9a-f]+)',matrix)]
    assert len(data)==13
    text=(ref/'Atoms.lean').read_text()
    packed=int(re.search(r'def unidx .*?0x([a-f0-9]+)',text,re.S)[1],16)
    shifts={(packed >> (9*i)) & 511:i for i in range(13)}
    reverse=int(re.search(r'def idx .*?0x([a-f0-9]+)',text,re.S)[1],16)
    assert all(13-((reverse>>(4*j))&15)==shifts.get(j,13) for j in range(512))
    return data,shifts


def evaluate(group, digits, tables, shifts):
    records=[(x&7,(x>>3)&63,(x>>9)&255,((x>>17)&2097151)-1048576,
              (x>>38)&67108863) for x in group]
    for s,r,a,c,f in records:
        cf=c*f
        for t,u,b,d,_ in records:
            ch=s if t==0 else s+6 if s==t else 13
            if ch<13:
                z=tables[ch][64*r+u]-128
                if z:
                    v=z*cf*d
                    i=shifts.get(a+256-b)
                    lane=0 if i is None else 1+2*(13*ch+i)+(v<0)
                    assert abs(v)<1<<80
                    digits[lane]+=abs(v)
    return len(records)


def check(project,gen):
    tables,shifts=terms(project)
    data=destination(gen)
    nblocks=(EVENTS+N-1)//N
    assert not any(data[nblocks:])
    visible={}
    count=groups=pairs=leaves=joins=total=0
    previous=-1

    with (gen/'MobileGrouped.lean').open() as f:
        lines=(line.strip() for line in f if line.strip())
        for line in lines:
            if line.startswith('noncomputable def '):
                break
        for i in range(nblocks):
            assert line==f'noncomputable def mobileLit{i} : Nat := mobileEventsDstB{i//16}[{i%16}]!', i
            line=next(lines)
        while not line.startswith('noncomputable def mobileTotal'):
            decl,proof=next(lines),next(lines)
            m=SEGMENT.fullmatch(decl)
            assert m,decl[:120]
            name,a,b,i,j,middle,lo,hi,alias=m.groups()
            a,b,i,j,lo,hi=map(int,(a,b,i,j,lo,hi))
            assert 0<=a<N and 0<=b<=N and 0<=i<j<nblocks
            assert middle==','.join(f'mobileLit{z}' for z in range(i+1,j))
            assert name==alias and name not in visible
            h=f'noncomputable def {name}P : Nat := '
            assert line.startswith(h)
            start,end=N*i+a,N*j+b
            if name.startswith('mobileSeg'):
                assert name==f'mobileSeg{leaves}' and start==count
                typ=decl.split(' : Segment ',1)[1].split(' :=',1)[0]
                head=f'Linear.fastSegment {typ} ' if proof.startswith('Linear.fastSegment ') else f'segment {typ} '
                assert proof.startswith(head) and proof.endswith(' (by decide +kernel)')
                length,encoded=proof[len(head):].split()[:2]
                steps=int(encoded,0).to_bytes(int(length),'little')
                digits=[0]*339
                lens=[]
                xs=list(lanes(data[i:j+1]))[a:(j-i)*N+b]
                for key,group in groupby((x for x in xs if x),key=lambda x:x>>64):
                    assert lo<=key<hi and previous<key,(name,key)
                    previous=key
                    size=evaluate(group,digits,tables,shifts)
                    lens.append(size)
                    groups+=1
                    pairs+=size*size
                assert lens and bytes(lens[:-1])==steps
                assert sum(lens)==min(end,EVENTS)-start
                assert max(digits)<1<<128
                proposal=int(line[len(h):],0)
                actual=sum(v<<(128*z) for z,v in enumerate(digits) if v)
                assert proposal==actual,(name,"wrong subtotal")
                total+=actual
                count=end
                leaves+=1
                if leaves%2048==0:
                    print(f"Verified {leaves:,} segment totals and {pairs:,} ordered pairs.",flush=True)
            else:
                assert name==f'mobileJoin{joins}'
                l,r=line[len(h):].split(' + ')
                assert l.endswith('P') and r.endswith('P')
                assert proof==f'{l[:-1]}.join {r[:-1]}'+3*' (by decide +kernel)'
                p,q,lp,lq=visible.pop(l[:-1])
                u,v,lu,lv=visible.pop(r[:-1])
                assert (p,q,v)==(start,u,end) and (lp,lq,lv)==(lo,lu,hi)
                assert lo<=lq<=hi
                joins+=1
            visible[name]=start,end,lo,hi
            line=next(lines)

        assert (count,groups,pairs)==(N*nblocks,1730612,36172124)
        assert len(visible)==1 and leaves==joins+1==15663
        root,=visible
        assert visible[root]==(0,count,0,1<<128)
        assert int(line.split(':=')[1],0)==total
        assert total>>(128*339)==0 and total%2**128==0
        checked=(project/'Kagome/Certificate/CheckMobileTable.lean').read_text()
        assert int(re.search(r'def mobileExpected : Nat := (0x[0-9a-f]+)',checked)[1],0)==total
        tail=' '.join(lines)
        pad=len(data)-nblocks
        assert (f'Segment.deliver {root} {pad} mobileEventsDst mobileTotal '
                f'(by rfl) (by decide +kernel)') in tail

    print(f"Matched {leaves:,} segments, {joins:,} joins, {groups:,} groups and {pairs:,} ordered pairs.",flush=True)
    print("Computed packed total equals mobileExpected. The omitted-support digit is zero.",flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project',type=Path,default=Path.cwd())
    parser.add_argument('--generated',type=Path)
    args=parser.parse_args()
    check(args.project,args.generated or args.project/'reflection/generated')
