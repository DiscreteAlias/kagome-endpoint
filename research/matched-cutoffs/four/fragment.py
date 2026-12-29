import numpy as np
from itertools import combinations, product
from functools import lru_cache
from collections import defaultdict
from rings import masks,modes
D=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
flat=[[(0,0)],[(0,0),(1,0)],[(0,0),(5,0)],[(0,0),(1,0),(0,1)],[(0,0),(1,0),(-1,1)],[(0,0),(1,0),(-1,0)],[(0,0),(1,0),(5,0)],[(0,0),(5,0),(10,0)]]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
@lru_cache(None)
def pop(k):return k.bit_count()
@lru_cache(None)
def canon(f,b):
    def rot(x,z,t):return sum(1<<((t+z*i)%6) for i in range(6) if x>>i&1)
    return min((rot(f,z,t),rot(b,z,t)) for z in (-1,1) for t in range(6))
def slot(n,k,f,b,p):
    f,b=canon(f,b)
    return n,k,f,b,p
def enumeration(charges):
    roots=set(); rows=set()
    for T in flat:
        m=len(T)
        E=[(i,j)for i,j in combinations(range(m),2)if sub(T[j],T[i]) in D]
        bit=lambda i,j:1<<D.index(sub(T[j],T[i]))
        for z in range(1<<len(E)):
            occ=[0]*m;f=[0]*m
            for e,(i,j) in enumerate(E):
                f[i]|=bit(i,j);f[j]|=bit(j,i)
                if z>>e&1:occ[i]|=bit(i,j);occ[j]|=bit(j,i)
            for r in product(range(7),repeat=m):
                q=sum(r)+pop(z)-m
                if q not in charges:continue
                allow=[[0,1]if a==1 and b else[1] for a,b in zip(r,occ)]
                for p in product(*allow):
                    row=[]
                    for i in range(m):
                        n=r[i]+pop(occ[i])
                        h=sum(bit(i,j) for j in range(m) if i!=j and p[j]==0 and sub(T[j],T[i]) in D and occ[j]==bit(j,i))
                        assert h&occ[i]==h
                        k=m-1-pop(h)
                        a=slot(n,k,f[i]^h,occ[i],p[i])
                        roots.add(a[:3]);row.append(a)
                    rows.add((q,tuple(sorted(row))))
    terms=sorted({a for _,row in rows for a in row})
    ix={a:i for i,a in enumerate(terms)}
    return sorted(roots),terms,ix,[(q,tuple(ix[a]for a in row))for q,row in sorted(rows)]
def star(root,ix):
    n,k,f=root
    states=[];lookup={}
    transform=[];prices=[]
    for b in range(64):
        r=n-pop(b)
        if not(0<=r<=6 and pop(b&~f)+k<=2):continue
        W=modes(r,b!=0)
        for i in range(W.shape[1]):
            p=int(not(r==1 and b and i==0))
            a=slot(n,k,f,b,p)
            prices.append(ix[a])
        transform.append(W)
        for m in masks[r]:
            lookup[m+(b<<6)]=len(states)
            states.append(m+(b<<6))
    import scipy.linalg as la
    L=la.block_diag(*transform)
    G=(L*L).sum(axis=0)
    H=np.zeros((len(states),)*2,dtype=np.int64)
    for i,j in enumerate(states):
        for r in range(6):
            bits=[1<<r,1<<((r+1)%6),64<<r]
            H[i,i]+=pop(sum(bits)&j)**2
            for x,y in combinations(bits,2):
                if bool(x&j)==bool(y&j):continue
                t=lookup.get(j^x^y)
                if t is not None:H[i,t]+=1
    return L.T@H@L,G,np.array(prices)
def allmat(charges):
    roots,terms,ix,rows=enumeration(charges)
    M=[]
    for rt in roots:
        H,D,T=star(rt,ix)
        M.append((H,D,T))
    return terms,rows,M
def verify(charges):
    from continuum import gram
    from pathlib import Path
    terms,rows,M=allmat(charges)
    f=Path(__file__).with_name('q'+''.join(map(str,charges))+'.txt')
    x=np.loadtxt(f,dtype=np.int64)
    assert x.shape==(len(terms),) and -10**8<x.min() and x.max()<10**8
    for H,D,T in M:
        gram(10**6*H-2*np.diag(D*x[T]))
    cost={j:min(sum(int(x[i]) for i in row)for q,row in rows if len(row)==j)for j in (1,2,3)}
    print('charges, slots, sums, matrices, grade floors / 10^6',charges,len(terms),len(rows),len(M),cost)
    return cost
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python assertions')
    a=verify([0]);b=verify([2]);c=verify([3,4,5])
    y=min(a[j]+b[k]for j in a for k in b if j+k<=4)
    print('neutral and double combined',y,'/ 10^6')
    assert y>=500575 and min(c.values())>=961649
