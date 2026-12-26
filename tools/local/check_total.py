"""Reconstruct all three displacement columns from the generated packed total."""
from pathlib import Path
import re
import sys
from itertools import chain
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from check_packet import expected
from generate_groups import HERE, SHIFTS
from events import rows


def check(tag):
    path = HERE.parents[1]/'reflection/generated'/(tag.capitalize()+'Grouped.lean')
    with path.open() as f:
        line, = [line for line in f if line.startswith('noncomputable def '+tag+'Total :')]
    total=int(line.split(':=')[1],16)
    mask=(1<<128)-1
    def val(c,i):
        q=total>>(128*(1+2*(13*c+i)))
        return (q&mask)-((q>>128)&mask)
    assert total&mask==0 and total>>(128*339)==0
    observed={}
    for i,d in enumerate(SHIFTS):
        x=(d-256+16)//32
        y=d-256-x*32
        j=SHIFTS.index(512-d)
        v=(val(0,i),sum(val(c,i)+val(c,j) for c in range(1,7)),sum(val(c,i) for c in range(7,13)))
        if any(v): observed[x,y]=v
    assert observed=={k:(v[0],v[2],v[4]) for k,v in expected(tag).items()}
    print(tag,'three columns match across',len(observed),'displacements, with zero omitted mass',flush=True)
    net = HERE.parents[1]/'reflection/generated'
    module = tag.capitalize()+'Dst'
    target=net/(module+'.lean')
    if not target.is_file():
        target=net/(tag+'_generated')/(module+'.lean')
    if target.is_file():
        xs=iter(sorted(chain.from_iterable(rows(tag,base=HERE.parents[1]))))
        count=0
        imports=re.findall(r'import ('+module+r'Chunk\d+)',target.read_text())
        paths=[target.parent/(m+'.lean') for m in imports] or [target]
        size=0
        for path in paths:
            with path.open() as f:
                for line in f:
                    for word in re.findall('0x[0-9a-f]+',line):
                        raw=int(word,16).to_bytes(24*256,'little')
                        for pos in range(0,len(raw),24):
                            record=int.from_bytes(raw[pos:pos+24],'little')
                            assert record==next(xs,0)
                            count+=bool(record)
                            size+=1
        assert size==1<<(count-1).bit_length()
        assert next(xs,None) is None
        print(tag,count,'events agree with sorted destination and trailing padding')


if __name__ == '__main__':
    for tag in sys.argv[1:]:
        check(tag)
