"""Exact verification of the four-mark contact form and its boundary."""
from collections import defaultdict
from fractions import Fraction as Q
from spectators import base, masks, modes, enumeration, slot, get, block
from continuum import gram
from scipy.linalg import solve
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")

unit = 10**6


def check_prices(R,S,ix,rows,name,floor):
    x = np.loadtxt(base/name,dtype=np.int64)
    assert x.shape == (len(S),) and np.max(abs(x)) < 20000000
    for root in R:
        H,d,J = block(root,ix)
        assert 0 < min(d) and max(d) <= 12 and np.max(abs(H)) < 10000
        Q0 = unit*H-2*np.diag(d*x[J])
        # In particular every principal submatrix used below is >= I.
        gram(Q0-np.diag(d))
    floors=[min(sum(int(x[j]) for j in p) for p in rows if len(p)==m) for m in range(1,5)]
    print("PASS",name,"grade floors / 1e6",floors)
    assert min(floors)>=floor
    return dict(zip(S,x))


def norms():
    v=[0,100000000,100016688,100128684,100485952,101818062,104988830,109963208]
    d=defaultdict(int)
    src=base.parent/'dressed-contact'/'edge.dat'
    first,*lines=src.read_text().splitlines()
    assert first=='rows 2475348'
    for line in lines:
        t,*a=line.split()
        if t=='D':
            m,w,c=map(int,a)
            if w<=1:
                d[m]+=c*v[m]**2
    return d


def sources():
    data=defaultdict(list)
    lines=(base/'ports.dat').read_text().splitlines()
    assert len(lines)==899
    for line in lines:
        n,k,F,G,mass,*a=map(int,line.split())
        assert mass>0 and not len(a)%3 and not G&~F and not F&~18
        assert 1<=n<=4 and 0<=k<=2 and F.bit_count()<=k
        assert len(set(a[::3]))==len(a)//3
        data[n,k,F,G if n<=3 else 0].append((mass,a))
    return data


def reduced(n,k,F,G,prices):
    H,d,_=get(n,k,F)
    look={}
    charges=[]
    keep=[]
    for b in range(64):
        z=n-b.bit_count()
        if not (0<=z<=6 and (b&~F).bit_count()+k<4):
            continue
        if z==1:
            labels=([0] if b else [])+[2,4,8,16,32]
        elif z==0:
            labels=[1]
        else:
            labels=masks[z]
        assert len(labels)==modes(z,b!=0).shape[1]
        for j in labels:
            # Negative horizontal directions 2,3 would give span at least 3.
            keep.append(not b&12)
            if keep[-1]:
                look[64*b+j]=len(charges)
                charges.append(prices[slot(n,k,F,G,b,int(j!=0))])
    assert len(keep)==len(d)
    Q0=unit*H[np.ix_(keep,keep)]-2*np.diag(d[keep]*charges)
    return Q0,look


def response(Q0,look,L):
    # Each column pair corresponds to one fixed exterior. The solve is
    # only a proposal. Use Q0 >= I to bound the exact error from above.
    V=np.zeros((len(look),2*len(L)),dtype=object)
    for i,(mass,a) in enumerate(L):
        for j,p,q in zip(*[a[t::3] for t in range(3)]):
            if j in look:
                V[look[j],2*i:2*i+2]=[p,q]
    if not V.any():
        return np.zeros((2,2),dtype=object)
    Y=solve(Q0,V.astype(float),assume_a='pos')
    Y=np.array([[round(t) for t in row] for row in Y],dtype=object)
    T=V-Q0.astype(object)@Y
    B=np.zeros((2,2),dtype=object)
    for i,(mass,a) in enumerate(L):
        j=slice(2*i,2*i+2)
        Z=V[:,j].T@Y[:,j]+Y[:,j].T@T[:,j]+T[:,j].T@T[:,j]
        assert Z[0,1]==Z[1,0]
        B+=mass*Z
    return B


def boundary(prices,d,data):
    den=sum(d.values())
    bound=0
    for r in [1,2,3]:
        value=0
        for h in (0,1,32,33):
            if h.bit_count()>=r:
                continue
            for g in (0,1,32,33):
                if g&~h:
                    continue
                B=np.zeros((2,2),dtype=object)
                for (n,k,F,G),L in data.items():
                    if r+k<=3:
                        A,look=reduced(n,k+r,F|h,G|g if n<=3 else 0,prices)
                        B+=response(A,look,L)
                # Smallest integer multiple of 1e-6 majorizing this 2 by 2 form.
                a,b,c=unit*unit*B[0,0],unit*unit*B[0,1],unit*unit*B[1,1]
                lo,hi=0,unit
                while hi-lo>1:
                    mid=(lo+hi)//2
                    t=2*den*mid
                    if min(t-a,t-c)>0 and (t-a)*(t-c)>b*b:
                        hi=mid
                    else:
                        lo=mid
                assert hi<unit
                value=max(value,hi)
        print("PASS spectator",r,"response <",value,"/ 1e6")
        bound+=4*Q(d[r]*value,den*unit)
    print("PASS total boundary cost <",int(bound*unit)+1,"/ 1e6")
    return bound


if __name__=="__main__":
    R,S,ix,rows=enumeration()
    assert (len(R),len(S),len(rows))==(155,972,3906)
    print("PASS stars, slots and sums",len(R),len(S),len(rows))
    check_prices(R,S,ix,rows,"global.txt",276800)
    p=check_prices(R,S,ix,rows,"coupled.txt",271400)
    b=boundary(p,norms(),sources())

    assert b<Q(".296")
    import importlib.util
    spec=importlib.util.spec_from_file_location("seam",base.parent/"overlap"/"verify.py")
    seam=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(seam)
    seam.load()
    t=seam.kernel(4)
    c=sum(t.values())
    assert c==Q(394870147303365036853936299698747003,1565798188155952972930184519887742001)
    q=Q(".195")
    slope=seam.penalty({p:-z for p,z in t.items()},q)
    ceiling=c+q*slope
    assert slope<=Q(".098200573154") and c+Q(".00015")*slope<Q(".2522")
    assert ceiling<Q(".2714")
    print("PASS q <= .195, C upper / 1e12",1+int(ceiling*10**12))
    for r in range(3,11):
        margin=seam.surplus(r,q)-seam.debit(r,ceiling)
        assert margin>=0
        print("PASS span",r,"surplus after all seam costs / 1e12",int(margin*10**12))
        if r==3:
            assert margin>Q(".340")>Q("1.07")**2*Q(".296")
    print("PASS four-mark contact with all eligible crossings, coupling through 1.07")
