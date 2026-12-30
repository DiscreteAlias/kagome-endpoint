"""Exact joint price and two-spectator checks through one adjacency."""
import sys
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import numpy as np
import scipy.linalg as la
from scipy.sparse import csr_matrix
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent / "five-contact"))
import layer as l
import stars as s
from layer import D,sub,gram,BONUS
from rings import modes
U=10**6

@lru_cache(None)
def same(f,e,b):
    return min((l.rotate(f,d,h),l.rotate(e,d,h),l.rotate(b,d,h)) for d in (1,-1) for h in range(6))

@lru_cache(None)
def slot(kind,n,f,e,b,p):
    f,e,b=same(f,e,b)
    return kind,n,f,e,b,p

def matrix(root):
    kind,n,f,e=root
    avail=f if kind==0 else 63
    A=l.form(avail,n)[0]
    pieces=[];labels=[]
    for b in range(64):
        z=n-b.bit_count()
        if b&~avail or z<0 or z>6:continue
        if e&~b or (kind and (b&~f).bit_count()>1):
            pieces.append(np.zeros((len(s.masks[z]),0),dtype=np.int64))
            continue
        w=modes(z,bool(b))
        pieces.append(w)
        for j in range(w.shape[1]):
            p=int(not (b and z==1 and not j))
            labels.append(slot(kind,n,f,e,b,p))
    L=csr_matrix(la.block_diag(*pieces))
    norm=L.T@L
    d=norm.diagonal()
    assert norm.nnz==len(d) and d.min()>=1
    return (L.T@csr_matrix(A)@L).toarray(),d,labels

def rows_gen():
    _,index,_=s.enumeration()
    prices=list(map(int,(s.base/'prices.txt').read_text().split()))
    ext={}
    for xy in l.supports()+[x for x in s.supports() if len(x)==4]:
        m=len(xy)
        x=[z[0] for z in xy]
        bits=[[1<<D.index(sub(t,u)) if sub(t,u) in D else 0 for t in xy] for u in xy]
        edges=[(i,j) for i,j in combinations(range(m),2) if bits[i][j]]
        if m==4 and (max(x)>1 or len(edges)>1):continue
        if m==5:
            eligible=set()
            for h in range(m):
                if not any(bits[h]):continue
                ex=[x[i] for i in range(m) if i!=h]
                if max(ex)-min(ex)<=1 and sum(h!=i and h!=j for i,j in edges)<=1:
                    eligible.add(h)
            if not eligible:continue
        f=list(map(sum,bits))
        exkeys={}
        if max(x)==2:
            for i in range(m):
                if x[i]==1:continue
                a=f[i] if x[i]==0 else l.rotate(f[i],1,3)
                key=min(a,l.rotate(a,-1,5))
                if key not in ext:ext[key]=l.certify(True,key,140000)[0]
                exkeys[i]=ext[key]
        for mask in range(1<<len(edges)):
            b=[0]*m
            for k,(i,j) in enumerate(edges):
                if mask>>k&1:b[i]|=bits[i][j];b[j]|=bits[j][i]
            for rings in s.occupations(m,mask.bit_count()):
                n=[a+v.bit_count() for a,v in zip(rings,b)]
                for p in product(*[[0,1] if a==1 and v else [1] for a,v in zip(rings,b)]):
                    row=[]
                    const=0
                    for i in range(m):
                        e=sum(t for j,t in enumerate(bits[i]) if not p[j] and b[j]==bits[j][i])
                        k=m-1-e.bit_count()
                        sel=False
                        if k==3:
                            y=-1 if not e else bits[i].index(e)
                            if m==4 or y in eligible:
                                # All three persistent rings are nonreference unless
                                # the actor is isolated and the other two endpoints
                                # carry the unique edge. In either case the block is used.
                                sel=True
                        two=False
                        if k==2 and f[i]==e and 2<=n[i]<=5:
                            # Both old spectators are independent, the only occupied edges
                            # are forced, and at least one one-edge parent is active.
                            other=[j for j in range(m) if j!=i and not bits[i][j]&e]
                            live=m==4 or any(bits[i][h]&e for h in eligible)
                            if live:
                                assert len(other)==2 and mask.bit_count()==m-3
                                assert not bits[other[0]][other[1]]
                                assert b[i]==e
                                two=True
                        if two:
                            split=n[i]==2 and min(rings[j] for j in other)==1
                            if m==4:
                                const+=(LIVE if p[i] else ALT) if split else ACTIVE[n[i]]
                            else:
                                cls=0 if max(x)<=1 else (1 if all(x[j]==x[i] for j in other) else 2)
                                const+=(PAIR if split else DOUBLE[n[i]])[cls]
                        elif sel:
                            assert (f[i]^e).bit_count()<=1
                            row.append(slot(1,n[i],f[i]^e,0,b[i],p[i]))
                        elif m==4:
                            g=sum(t for j,t in enumerate(bits[i]) if t and t&~e and n[i] in (1,2,3)
                                  and n[j]-int(bool(b[i]&t))>=2)
                            key=s.orient(0,0,n[i],k,f[i]^e,g,b[i],p[i])
                            pr=prices[index[key]]
                            if n[i]>=4 and k==3 and p[i] and rings[i]:
                                assert f[i]==0
                                pr-=(3*U**2+BONUS[n[i]][0]-1)//BONUS[n[i]][0]
                            const+=pr
                        elif i in exkeys:
                            const+=exkeys[i]+70000*(2*n[i]-2-b[i].bit_count())+400000*(e.bit_count()-int(not p[i] and b[i].bit_count()==1))
                            if x.count(x[i])==1 and f[i].bit_count()==1 and e==0 and n[i]==2 and not p[i]:
                                assert f[i] in (1,4,8,32) and b[i]==f[i]
                                const+=200000
                        else:
                            row.append(slot(0,n[i],f[i],e,b[i],p[i]))
                            if n[i] in BONUS and k==3:
                                const-=BONUS[n[i]][f[i].bit_count()-1]
                    yield tuple(sorted(row)),const
def problem():
    rows={}
    for row,c in rows_gen():rows[row]=min(rows.get(row,c),c)
    roots=sorted({s[:4] for row in rows for s in row})
    mats=[matrix(r) for r in roots]
    slots=sorted({k for A,d,L in mats for k in L})
    ix={k:i for i,k in enumerate(slots)}
    rows=[(tuple(ix[k] for k in row), c)for row,c in sorted(rows.items())]
    mats=[(A,d,np.array([ix[j] for j in L])) for A,d,L in mats]
    return slots,rows,mats


ACTIVE={2:-100000,3:267000,4:600000,5:600000}
DOUBLE={2:(-260000,-140000,380000),3:(0,420000,520000),
        4:(660000,660000,660000),5:(800000,800000,800000)}
LIVE=-50000
ALT=6000
PAIR=(-280000,-100000,380000)
ZERO=124000

def check_two():
    _,index,_=s.enumeration()
    prices=list(map(int,(s.base/'prices.txt').read_text().split()))
    old=lambda n,b,p:prices[index[(0,n,2,0,0,b,p)]]
    # Both base triples containing a two-particle ring take a discount.
    assert old(0,0,1)-210000+old(3,0,1)==300427
    assert old(1,0,1)+2*ZERO==271893
    assert old(2,0,1)==188338 and old(2,1,0)==156137
    for n,split in [(2,False),(2,True),(3,False),(4,False),(5,False)]:
        T=l.form(63,n)[0]
        pieces=[]; labels=[]
        for b in range(64):
            z=n-b.bit_count()
            if not 0<=z<=6:continue
            if b.bit_count()>2:
                pieces.append(np.zeros((len(s.masks[z]),0),dtype=np.int64))
                continue
            W=modes(z,bool(b))
            pieces.append(W)
            for j in range(W.shape[1]):
                p=int(not(b and z==1 and j==0))
                labels.append([b,p])
        L=csr_matrix(la.block_diag(*pieces))
        norm=L.T@L
        d=norm.diagonal()
        assert norm.nnz==len(d) and d.min()>=1 and d.max()<=12
        A=(L.T@csr_matrix(T)@L).toarray()
        assert abs(A).max()<=10000
        count=0
        # If all three centers share a column, use any live directions.
        # Otherwise orient inward to the right (mask 51).
        for side in (False,True):
            if side and n>=4:continue   # Constant double price, all masks checked above
            for active in range(1,64):
                if side and (active&12):continue
                if n>=4 and same(active,0,0)[0]!=active:continue
                t=[]; dormant=[]; both=[]
                for b,p in labels:
                    one=b.bit_count()==1
                    dormant.append(one and not b&active)
                    both.append(b.bit_count()==2)
                    if not b:t.append(ZERO if split else (-210000 if n==2 else old(n,0,1)))
                    elif one:
                        if split and b&active:t.append(LIVE if p else ALT)
                        else:t.append(ACTIVE[n] if p and b&active else old(n,1,p))
                    else:
                        cls=0
                        if b&12 and (side or b&33):
                            cls=2 if side else 1
                        t.append((PAIR if split else DOUBLE[n])[cls])
                G=U*A - np.diag(2*d*t)
                G[np.ix_(dormant,both)]=0
                G[np.ix_(both,dormant)]=0
                gram(G)
                count+=1
        print('PASS two spectators',n,'particles, balanced split',split,count,'direction tests',flush=True)

def check_joint():
    keys,rows,mats=problem()
    v=[int(x) for x in (base/'prices.txt').read_text().split()]
    assert len(v)==len(keys)==371 and max(map(abs,v))<20*U
    assert len(rows)==13895 and len(mats)==125
    x=np.array(v,dtype=np.int64)
    for A,d,ix in mats:
        assert abs(A).max()<=10000 and 1<=min(d)<=max(d)<=12
        gram(U*A - np.diag(2*d*x[ix]))
    cost=min(c+sum(v[j] for j in row) for row,c in rows)
    assert cost>=321000
    print('PASS',len(v),'prices,',len(rows),'rows,',len(mats),'stars, floor',cost,'/ 1e6')

def check_extreme():
    # Reverify the whole product response with extra price on the alternating
    # actor of a single inward edge and no forced neighbor.
    sys.path.insert(0,str(base.parent / "product-return"))
    import response
    original=response.block
    seen=set()

    @lru_cache(None)
    def charged(n,f,ell,price):
        M,keys=original(n,f,ell,price)
        if n==2 and f in (1,32) and ell==0:
            assert price==71138
            M=M.copy()
            j=keys[64*f]
            M[j,j]-=12*200000
            gram(M-12*np.eye(len(M),dtype=np.int64))
            seen.add(f)
        return M,keys

    try:
        response.block=charged
        response.test_response(response.prices())
    finally:
        response.block=original
    assert seen=={1,32}
    print('PASS extreme alternating prices and full product response')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check_extreme()
    check_two()
    check_joint()
