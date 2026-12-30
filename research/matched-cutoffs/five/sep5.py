"""A separated one-plus-one trial with five marks, at general total momentum."""
import contact_star as cs, numpy as np
from itertools import combinations
from scipy import sparse as sp, linalg as la
from sepupper import propose
def origin(s):
    x,y=min(s)
    return tuple(sorted((a-x,b-y) for a,b in s))

# Assemble the real part of the one-region Bloch matrix at (pi,pi)+k/2.
def domain():
    pairs={origin([cs.Z,v]) for v in cs.D}
    disk={(x,y) for x in range(-2,3) for y in range(-2,3) if abs(x+y)<=2}
    shapes={origin([cs.Z,d,v]) for d in cs.D for v in disk if v not in (cs.Z,d) and
            (v in cs.D or cs.sub(v,d) in cs.D)}
    pairs.update(origin(t) for s in shapes for t in combinations(s,2))
    shapes=[(cs.Z,)]+sorted(pairs)+sorted(shapes)
    extra=sorted(set(p for s in shapes for p in combinations(s,len(s)-1) if p)-set(shapes))
    H,d,w,rows=cs.build(shapes+extra)
    howmany=rows[len(shapes)][0]
    tag=np.concatenate([np.full(len(r),len(s),dtype='i') for s,r in zip(shapes+extra,rows)])
    I,J,A=sp.find(H[:howmany])
    same=(tag[I]==tag[J])
    assert np.all(J[same]<howmany)
    parent=(tag[I]==tag[J]+1)
    assert np.all(same | parent | (tag[I]+1==tag[J]))
    moved,dx,dy=np.arange(len(d)),np.zeros(len(d),dtype=int),np.zeros(len(d),dtype=int)
    for S,p in zip(extra,rows[len(shapes):]):
        v=rows[shapes.index(origin(S))]
        assert np.array_equal(w[p,:,2:],w[v,:,2:]) and np.array_equal(d[p],d[v])
        moved[p]=v
        dx[p],dy[p]=min(S)
    G=sp.csr_matrix((A[same],(I[same],J[same])),shape=(howmany,)*2)
    terms={(0,0):G}
    assert G.shape==(49149,49149) and (G-G.T).nnz==0 and len(shapes)==21
    # Additional phase exp(i k.c/2) at the support centroid c.
    # Store displacements in sixths of a lattice unit, preserving the
    # original (pi,pi) signs of the exact reanchorings.
    centers=np.zeros((len(d),2),dtype=np.int64)
    for S,p in zip(shapes+extra,rows):
        centers[p]=np.sum(S,axis=0)*(6//len(S))
    shifts=centers[J]-centers[I]
    for x,y in sorted(set(map(tuple,shifts[parent]))):
        take=parent & (shifts[:,0]==x) & (shifts[:,1]==y)
        sign=1-2*((dx[J[take]]+dy[J[take]])%2)
        T=sp.csr_matrix((A[take]*sign,(I[take],moved[J[take]])),shape=G.shape)
        terms[int(x),int(y)]=terms.get((x,y),0)+T+T.T
    return terms,d[:howmany],tag[:howmany]

def evaluate():
    terms,d,m=domain()
    I,Y,A=propose(sum(terms.values()),d,m)
    g=np.repeat([1,2,3],[z.shape[1] for z in Y])
    F=np.block([[u.T@(A[i][:,j]@v) for j,v in zip(I,Y)] for i,u in zip(I,Y)])
    i,j=np.nonzero(g[:,None]+g[None,:]<=5)
    L=np.kron(F,np.eye(len(g)))+np.kron(np.eye(len(g)),F)
    a=i*len(g)+j
    v=la.eigh(L[np.ix_(a,a)],subset_by_index=[0,0])[1].ravel()
    X=np.zeros((len(g),len(g)),dtype=np.int64)
    X[i,j]=np.rint(10**8*v).astype(np.int64)
    assert np.all(X[g[:,None]+g[None,:]>5]==0)
    # Round the selected coordinate columns, then use integer tests only.
    Z=np.rint(10**6*la.block_diag(*Y)/np.sqrt(d[:,None])).astype(np.int64)
    assert np.all((Z==0)|(m[:,None]==g[None,:]))
    assert Z.shape[0]==49149 and Z.shape[1]<=40
    assert int(Z.max())<2**21 and int(Z.min())>-(2**21)
    bound=int((Z**2).sum(axis=0).max())
    X=X.astype(object)
    def compress(B):
        assert B.dtype==np.int64 and (B-B.T).nnz==0
        n=int(abs(B).sum(axis=1).max())
        assert n<10**6 and n*bound<2**62
        nz=np.flatnonzero(np.diff(B.indptr))
        return (Z[nz].T@(B[nz,:]@Z)).astype(object)
    D=compress(sp.diags(d,dtype=np.int64).tocsr())
    norm=int((X*(D@X@D)).sum())
    assert norm>0
    num=bxx=bxy=byy=0
    for (x,y),term in terms.items():
        H=compress(term)
        val=int((X*(D@X@H+H@X@D)).sum())
        num+=val
        x,y=int(x),int(y)
        bxx+=max(0,-val)*x*x
        bxy+=max(0,-val)*x*y
        byy+=max(0,-val)*y*y
    # The phase is (kx*x+ky*y)/12. Rotate to coordinates with kx*ky<=0.
    assert 100000*num<68266*norm
    assert 100000*max(bxx,byy,-2*bxy)<3082*576*norm
    print('PASS five-mark one-plus-one trial below 0.34133 + 0.03082 q')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python assertions')
    evaluate()
