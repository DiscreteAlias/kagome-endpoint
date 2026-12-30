from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from pathlib import Path
D,N,C=(defaultdict(dict) for _ in range(3))
for line in Path(__file__).with_name('data').read_text().splitlines():
    kind,*values=line.split()
    *key,k,z=map(int,values)
    dic={'D':D,'N':N,'C':C}[kind][tuple(key)]
    assert k not in dic
    dic[k]=z
directions=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1),(0,0))
def bit(i):
    x,y=directions[i]
    return 2*(x%2)+y%2
P=range(4)
@cache
def den(h,p,d):return sum(z for k,z in D[h,p].items() if k<d)
@cache
def jump(h,p,e,d):return sum(z for k,z in N[h,p,e].items() if k<d)
@cache
def density(p,q,d):
    # Correction for 2H multiplied by 3. Keys are relative y separations.
    out=defaultdict(int)
    if d%2:
        r=(d-1)//2
        for h,a,b in ((0,p,q),(1,q,p)):
            for e in ((0,5) if h==0 else (2,3)):
                for t,u in C[h,a,r,e].items():
                    for s,v in C[1-h,b,r,6+e].items():
                        y=(t-s)*(1-2*h)
                        assert (y+a+b)%2==0
                        out[y]+=2*u*v
    return dict(out)
def valid(p,q,d):
    return (p//2+q//2+d)%2==0 and den(0,p,d)*den(1,q,d)>0
def nodes(d):
    return [(p,q,d) for p in P for q in P if valid(p,q,d)]
@cache
def row(p,q,d):
    left=den(0,p,d)
    right=den(1,q,d)
    assert valid(p,q,d)
    diagonal=3*(jump(0,p,6,d)*right+jump(1,q,6,d)*left)
    n=3*left*right
    potential=min([0]+list(density(p,q,d).values()))
    edges=defaultdict(int)
    for e,(x,y) in enumerate(directions[:6]):
        a,b=jump(0,p,e,d),jump(1,q,e,d)
        if a:edges[p^bit(e),q,d-x]+=3*abs(a)*den(1,q,min(d,d-x))
        if b:edges[p,q^bit(e),d+x]+=3*abs(b)*den(0,p,min(d,d+x))
    return n,diagonal,potential,dict(edges)
