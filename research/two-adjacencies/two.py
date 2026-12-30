"""Check two-adjacency openings with three nonreference spectator rings."""
import sys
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
rates={(0,2,2,2):607, (1,1,2,2):645}

sys.path.insert(0,str(base.parent / "adjacent-parents"))
from actors import slot, LIVE, ALT, ACTIVE, PAIR, DOUBLE, check_two, check_extreme


def matrix(root):
    kind,n,f,e=root
    avail=f if kind==0 else 63
    g=e if kind==2 else 0
    if kind==2:e=0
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
            labels.append(slot(kind,n,f,g if kind==2 else e,b,p))
    L=csr_matrix(la.block_diag(*pieces))
    norm=L.T@L
    d=norm.diagonal()
    assert norm.nnz==len(d) and d.min()>=1
    Q=(L.T@csr_matrix(A)@L).toarray()
    if kind==2:
        dormant=[bool((z[-2]&~z[2])==0 and z[-2])for z in labels]
        high=[bool(z[-2]&~z[2])for z in labels]
        Q[np.ix_(dormant,high)]=0;Q[np.ix_(high,dormant)]=0
    return Q,d,labels

def rows_gen():
    _,index,_=s.enumeration()
    prices=list(map(int,(s.base/'prices.txt').read_text().split()))
    ext={}
    for xy in l.supports()+[x for x in s.supports() if len(x)==4]:
        m=len(xy)
        x=[z[0] for z in xy]
        bits=[[1<<D.index(sub(t,u)) if sub(t,u) in D else 0 for t in xy] for u in xy]
        edges=[(i,j) for i,j in combinations(range(m),2) if bits[i][j]]
        if m==4 and (max(x)>1 or len(edges)>2):continue
        if m==5:
            eligible=set()
            for h in range(m):
                if not any(bits[h]):continue
                ex=[x[i] for i in range(m) if i!=h]
                if max(ex)-min(ex)<=1 and sum(h!=i and h!=j for i,j in edges)<=2:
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
            if m==4 and len(edges)==2 and mask:continue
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
                            dry=False
                            if m==4 or y in eligible:
                                dry= (len(edges) if m==4 else sum(a!=y and b0!=y for a,b0 in edges))==2
                                # At two edges the spectator, excluding the actor's
                                # incident bridges, must contain no occupied bridges.
                                sel=not dry or mask.bit_count()==b[i].bit_count()
                        two=False
                        if k==2 and f[i]==e and 2<=n[i]<=5:
                            # Both old spectators are independent, the only occupied edges
                            # are forced, and at least one one-edge parent is active.
                            other=[j for j in range(m) if j!=i and not bits[i][j]&e]
                            if (m==4 and len(edges)<=1 or m==5 and any(bits[i][h]&e and sum(u!=h and v!=h for u,v in edges)<=1 for h in eligible)):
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
                            assert (f[i]^e).bit_count()<=2
                            if dry:
                                a=f[i]^e
                                g=sum(t for j,t in enumerate(bits[i])if a&t and rings[j]>=2 and n[i]in (1,2,3))
                                row.append(slot(2,n[i],a,g,b[i],p[i]))
                                if m==5 and n[i] in BONUS and b[i]!=e:const-=BONUS[n[i]][a.bit_count()]
                            else:row.append(slot(1,n[i],f[i]^e,0,b[i],p[i]))
                        elif m==4:
                            g=sum(t for j,t in enumerate(bits[i]) if t and t&~e and n[i] in (1,2,3)
                                  and n[j]-int(bool(b[i]&t))>=2)
                            key=s.orient(0,0,n[i],k,f[i]^e,g,b[i],p[i])
                            pr=prices[index[key]]
                            assert k==2 and n[i]==1 and not rings[i]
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
    _,index,_=s.enumeration()
    prices=list(map(int,(s.base/'prices.txt').read_text().split()))
    for v in slots:
        t,n,f,g,b,p=v
        if t==2 and b and not b&~f:
            key=s.orient(0,0,n,3,f,g,b,p)
            pr=prices[index[key]]
            rows[(v,)]=min(rows.get((v,),10**8),271400-pr)
    rows=[(tuple(ix[k] for k in row), c)for row,c in sorted(rows.items())]
    mats=[(A,d,np.array([ix[j] for j in L])) for A,d,L in mats]
    return slots,rows,mats



def check():
    keys,rows,mats=problem()
    v=[int(x) for x in (base/'prices.txt').read_text().split()]
    assert len(v)==len(keys)==865 and max(map(abs,v))<20*U
    assert len(rows)==55572 and len(mats)==214
    x=np.array(v,dtype=np.int64)
    for A,d,ix in mats:
        assert abs(A).max()<=10000 and 1<=min(d)<=max(d)<=12
        gram(U*A - np.diag(2*d*x[ix]))
    _,index,_=s.enumeration()
    prices=list(map(int,(s.base/'prices.txt').read_text().split()))
    def old(j):
        t,n,f,g,b,p=keys[j]
        assert t==2 and not b and p
        return prices[index[s.orient(0,0,n,3,f,g,0,1)]]
    floors={}
    uniform={}
    common=10**9
    for row,c in rows:
        cost=c+sum(v[j] for j in row)
        if len(row)==4 and all(keys[j][0]==2 and not keys[j][4] for j in row):
            split=tuple(sorted(keys[j][1] for j in row))
            assert c==0
            if max(split)<=2:
                initial=sum(old(j) for j in row)
                flat=(36*cost+64*initial)//100
                uniform[split]=min(uniform.get(split,10**9),flat)
                r=rates[split]
                cost=(r*r*cost+(U-r*r)*initial)//U
            floors[split]=min(floors.get(split,10**9),cost)
        elif len(row)==1 and keys[row[0]][0]==2 and not keys[row[0]][4]&~keys[row[0]][2]:
            # Row constant includes 271400 less the original inactive price.
            assert cost>=271400
        else:
            common=min(common,cost)
    assert len(floors)==9 and common>=289429
    assert uniform.keys()==rates.keys() and min(uniform.values())>=283275
    assert (1000-rates[(0,2,2,2)])**2==154449
    assert (1000-rates[(1,1,2,2)])**2==126025
    assert (271400-252200)*(289400-252200)>26700**2
    assert sum(1 for row in product(range(7),repeat=4) if sum(row)==6)==84
    assert sum(1 for row in product(range(3),repeat=4) if sum(row)==6)==10
    kept=[k for k,f in sorted(floors.items()) if f>=271400]
    print('PASS',len(v),'prices,',len(rows),'row tests,',len(mats),'stars, common floor',common,'/ 1e6')
    print('PASS two-edge count profiles',[(k,floors[k]) for k in kept])
    assert len(kept)==9
    print("PASS all high counts at full strength and low counts at",rates,"/ 1000")


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check_extreme()
    check_two()
    check()
