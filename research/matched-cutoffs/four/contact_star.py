"""One excess through three marks. Requires the 4/25 direct three-mark lemma."""
from math import isqrt
from itertools import combinations
import os, ctypes as ct
import numpy as np
from scipy import sparse as sp, linalg as la
from scipy.sparse.linalg import splu
if not __debug__: raise RuntimeError('Enable assertions')
lib=ct.CDLL(os.environ.get('STAR_LIB','./cs.so'))
ptr=ct.c_void_p
lib.data.restype=ct.POINTER(ct.c_int)
lib.sites.restype=ct.POINTER(ct.c_int8)
lib.squares.restype=None
U=10**6
N=10**10
F=6*144**2
D=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
Z=(0,0)
def checked(X):
    assert X.dtype==np.int64 and X.shape[0]==X.shape[1] and len(X)<=900
    Y=X.copy(order='C')
    j=lib.proves(len(Y),ptr(Y.ctypes.data))
    assert j==len(Y),(len(Y),j)
def sq(X):
    assert X.dtype==np.int64
    A=np.ascontiguousarray(X)
    q=(ct.c_uint64*2)()
    lib.squares(A.size,ptr(A.ctypes.data),q)
    return int(q[0])+(int(q[1])<<64)
def build(shapes):
    ar=np.array([s+((99,99),)*(3-len(s)) for s in shapes],dtype='i')
    n=lib.generate(len(shapes),ptr(ar.ctypes.data),1)
    z=lib.nnz()
    W,S,M,I,J,A=[np.ctypeslib.as_array(lib.data(j),[n if j<3 else z]).astype(np.int64) for j in range(6)]
    words=np.ctypeslib.as_array(lib.sites(),[n,3,4]).astype(int)
    H=sp.csr_matrix((A,(I,J)),shape=(n,n))
    assert (H-H.T).nnz==0 and 0<W.min()<=W.max()<=12**3 and abs(H.data).max()<100000
    return H,W,words,[np.flatnonzero(S==i) for i in range(len(shapes))]
def triple(X,shift):
    parents=list(combinations(sorted(X),2))
    H,D0,w,p=build(parents+[tuple(sorted(X))])
    k=p.pop()[0]
    C=H[k:,:k]
    if (8,0) in X: assert C[:,p[0]].nnz==0
    T=(500*H[k:,k:]-sp.diags(shift*D0[k:],dtype=np.int64)).tocsc()
    # T=500 times the shifted doubled form. Solve for columns of 500 T^-1 C.
    assert 1<=len(p)<=3 and k<=768 and T.shape[0]<=5200 and T.dtype==np.int64
    lu=splu(T.astype(float),permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0)
    ids=np.unique(C.nonzero()[1])
    Y=np.zeros(C.shape,dtype=np.int64)
    for i in range(0,len(ids),24):
        j=ids[i:i+24]
        Y[:,j]=np.rint(lu.solve(C[:,j].toarray().astype(float))*(500*N)).astype(np.int64)
    del lu
    ymax=max(-int(Y.min()),int(Y.max()))
    assert ymax<2**44
    assert int(abs(T).sum(axis=1).max())*ymax<2**61
    assert int(abs(C).sum(axis=0).max())*ymax<2**61
    R=500*N*C.toarray()-T@Y
    sy,sr=sq(Y),sq(R)
    # Q=T/500 >= (1/5) I, since the direct H >= 4/25 and W>=1.
    # N times the error norm is at most sqrt(sy sr)/(500 N)+5 sr/(250000 N).
    margin=(isqrt(sy*sr)+1)//(500*N)+1+(5*sr)//(250000*N)+1
    assert 0<margin<10**9
    raw=C.T@Y
    P=raw+raw.T
    assert max(-int(P.min()),int(P.max()))<2**61
    J=(P+1)//2 # rounded symmetrization
    J[np.diag_indices_from(J)]+=margin+k
    print('triple',X,'order',len(Y),'ports',k,'error units',margin,flush=True)
    return parents,H[:k,:k].toarray(),J,p,w[:k],D0[:k]
def charges(X,shift):
    parents,H,J,p,w,d=triple(X,shift)
    # Orthonormal proposals only. All tests are in the original integer basis.
    assert max(-int(J.min()),int(J.max()))<2**52
    K=J/(N*np.sqrt(np.outer(d,d)))
    B=[K[np.ix_(q,q)].copy() for q in p]
    for i,j in combinations(range(3),2):
        u,s,v=la.svd(K[np.ix_(p[i],p[j])],full_matrices=False)
        B[i]+=(u*s)@u.T
        B[j]+=(v.T*s)@v
    out=[]
    for q,b in zip(p,B):
        E=np.rint((b+b.T)*(U/2)*np.sqrt(np.outer(d[q],d[q]))).astype(np.int64)
        E[np.diag_indices_from(E)]+=700
        assert max(int(E.max()),-int(E.min()))<10**10
        out.append(E)
    checked(la.block_diag(*out)*(N//U)-J)
    return parents,H,out,p,w,d

def prot(p,h):
    x,y=p
    for _ in range(h): x,y=-y,x+y
    return x,y

def sub(a,b):
    return a[0]-b[0],a[1]-b[1]

def rotation(h):
    X=np.zeros((64,64),dtype=np.int64)
    X[1,0]=1
    V=[[1,-1,1,-1,1,-1],[1]*6,[2,1,-1,-2,-1,1],[0,1,1,0,-1,-1],
       [2,-1,-1,2,-1,-1],[0,1,-1,0,1,-1]]
    for i,v in enumerate(V):
        for j,c in enumerate(v): X[1<<i if i else 0,1<<j]=c
    for i in range(64):
        if i.bit_count()>=2: X[i,i]=1
    W=np.diag(X@X.T)
    rb=np.array([((m<<h)&63)+(m>>(6-h)) for m in range(64)])
    L=12*(X@X[:,rb].T)
    assert not np.any(L%W[:,None])
    L//=W[:,None]
    assert np.array_equal(L.T@np.diag(W)@L,144*np.diag(W))
    return [[(j,int(row[j])) for j in np.flatnonzero(row)]for row in L],rb

R=[rotation(h) for h in range(6)]
def pullback(src,dst,h,o):
    M,rb=R[h]
    keys={tuple(r[:2,2:].flatten()):i for i,r in enumerate(dst)}
    A=np.zeros((len(src),len(dst)),dtype=np.int64)
    for i,s in enumerate(src):
        (_,_,j,b),(_,_,k,d)=s[o],s[1-o]
        for x,t in M[j]:
            for y,u in M[k]: A[i,keys[x,rb[b],y,rb[d]]]=t*u
    assert abs(A).sum(axis=0).max()<=576
    return sp.csr_matrix(A)

def maxabs(X):
    return max(-int(X.min()),int(X.max()))

def test(shift,pair,vprice,uprice):
    assert -1000<=shift<=60 and 0<pair<U and 0<uprice<=vprice<U
    contact=[(Z,),((1,0),),(Z,(1,0)),(Z,(2,0))]
    H,d,w,p=build(contact)
    H=H.toarray()
    assert list(map(len,p))==[15,15,256,190] and np.all(d[:30]==36)
    A=H[:15,:15]
    coupling=H[:30,30:286]
    assert not np.any(H[:30,286:]) and not np.any(H[:15,15:30])
    assert np.array_equal(A,H[15:30,15:30])
    assert np.array_equal(w[:15,0,2],w[15:30,0,2])
    lanes=[(1,0),(2,0),(1,1),(5,0)]
    eff=[]; counts=[0]*4
    for g in range(4):
        q=p[2+int(g!=0)]
        eff.append(F*(U*H[np.ix_(q,q)]-2*pair*np.diag(d[q])))
    for t,z in enumerate([(0,1),(-1,1),(-1,0),(8,0)]):
        parents,B,out,b,v,e=charges((Z,(1,0),z),shift)
        def debit(g,h,o,r,mult):
            src=b[r]
            dst=p[2+int(g!=0)]
            L=pullback(v[src],w[dst],h,o)
            def pull(P): return L.T@(P@L)
            assert np.array_equal(pull(B[np.ix_(src,src)]),144**2*H[np.ix_(dst,dst)])
            assert np.array_equal(pull(np.diag(e[src])),144**2*np.diag(d[dst]))
            Y=mult*pull(out[r])
            assert maxabs(Y)<2**57 and maxabs(eff[g])<2**60
            eff[g]-=Y
            counts[g]+=mult
        if t<3:
            for r,(i,j) in enumerate(parents):
                for o in range(2):
                    for h in range(6):
                        a=prot(sub(i,j) if o else sub(j,i),h)
                        if a in lanes: debit(lanes.index(a),h,o,r,[2,6,3][t])
        else:
            assert parents[0]==(Z,(1,0))
            for g in range(1,4):
                for o in range(2):
                    ref=lanes[g] if not o else sub(Z,lanes[g])
                    for h in range(6):
                        if sub(ref,D[h]) not in D:
                            debit(g,h,o,1,3)
                            debit(g,(h+3)%6,o,2,3)
    assert counts==[48,66,60,72]
    print('incident charges x6',counts)
    for g,G in enumerate(eff):
        checked(G)
        print('positive pair block',lanes[g])
    G=eff[0]
    K=coupling@la.solve(G.astype(float)/(F*U),coupling.T,assume_a='pos')
    u,s,v=la.svd(K[:15,15:])
    prices=[]
    for M in (K[:15,:15]+(u*s)@u.T,K[15:,15:]+(v.T*s)@v):
        P=np.rint((U/2)*(M+M.T)).astype(np.int64)
        P[np.diag_indices_from(P)]+=2000
        assert maxabs(P)<10**9
        prices.append(P)
    checked(np.block([[G,F*U*coupling.T],[F*U*coupling,F*la.block_diag(*prices)]]))
    labels=w[:15,0,2]
    X=U*A
    for h in range(3):
        rb=R[h][1]
        T=(rb[labels][:,None]==labels[None,:]).astype(np.int64)
        X-=T.T@(prices[0]+prices[1])@T
    V=np.zeros((15,3),dtype=np.int64)
    for j,m in enumerate(labels):
        a,b=[k for k in range(6) if m>>k & 1]
        V[j,min(b-a,6+a-b)-1]=1
    V6=V@np.diag([1,1,2])@V.T
    checked(6*(X-2*36*uprice*np.eye(15,dtype=np.int64))-2*36*(vprice-uprice)*V6)
    print('PASS K3 millionths V',vprice,'U',uprice,'P2',pair,'P3',shift*1000)
if __name__=='__main__':
    test(47,156500,214000,170000)
    test(-790,126500,258000,214000)
