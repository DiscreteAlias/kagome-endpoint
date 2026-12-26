"""Exact, zero-free 192-bit events. Integers are checked by Lean against Replay.decode."""
import gzip
from pathlib import Path
from collections import Counter
from math import prod
def norm(j):
    return {0:6,2:6,4:12,16:12,8:4,32:4}.get(j,1)
def row_events(row):
    a,*r=map(int,row.split())
    ts=list(zip(r[0::3],r[1::3],r[2::3]))
    def one(x,y,o,ex):
        j=next((l for u,v,l in ts if l<64 and (x,y)==(u,v)),0)
        out=[(u-x,v-y,l) for u,v,l in ts if (u,v,l)!=ex and (l>=64 or (u,v)!=(x,y))]
        labels=[l for u,v,l in out if l<64]
        factor=6**(5-len(labels))*prod(map(norm,labels))
        key=sum(( ((u+8)*32+v+12)*128+l )<<(16*i) for i,(u,v,l) in enumerate(out))
        z=(x+2)*32+y+8
        val=o+(j<<3)+(z<<9)+((a+(1<<20))<<17)+(factor<<38)+(key<<64)
        assert val.bit_length()<=192 and 0<val
        return val
    events=[]
    for x,y,l in ts:
        if l<64:
            events.append(one(x,y,0,None))
        else:
            dx,dy=[(1,0),(0,1),(-1,1)][l-64]
            events.append(one(x,y,l-63,(x,y,l)))
            events.append(one(x+dx,y+dy,l-60,(x,y,l)))
    return events

def rows(which,base=Path('.')):
    with gzip.open(base/'data'/(which+'.txt.gz'),'rt') as f:
        for r in f:
            yield row_events(r)

if __name__=='__main__':
    import sys
    for which in sys.argv[1:]:
        cnt=Counter(e>>64 for row in rows(which) for e in row)
        print(which,'groups',len(cnt),'total',sum(cnt.values()),'max',max(cnt.values()),'pairs',sum(n*n for n in cnt.values()),flush=True)
