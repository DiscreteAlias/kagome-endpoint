"""Full exterior of two excess flips through three total marked centers."""
from rings import pair, single, masks, modes
import numpy as np
import scipy.linalg as la
if not __debug__:raise RuntimeError('Use Python assertions')
unit=10**6
floor=[0,499,381,1690,4380] # thousandths
price_floor=[-10,250,265,1190,3750] # thousandths
tau=553 # upper checkpoint in thousandths
def gram(B):
    # Certify B positive by integer Gram residual.
    n=len(B)
    assert B.dtype==np.int64 and n<=1300 and np.array_equal(B,B.T)
    assert int(B.max())<2**32 and int(B.min())>-(2**32)
    for margin in (1000,300,100,30):
        try:
            U=la.cholesky(B.astype(float)-margin*np.eye(n),lower=True)
        except la.LinAlgError:continue
        G=np.rint(U*32768).astype(np.int64)
        assert all(sum(x*x for x in row)<2**62 for row in G.tolist())
        from scipy.sparse import csr_matrix
        H=csr_matrix(G)
        R=(B<<30)-(H@H.T).toarray()
        assert int(R.max())<2**51 and int(R.min())>-(2**51)
        if (2*R.diagonal()>np.abs(R).sum(axis=1)).all():return
    raise ArithmeticError((n,margin,la.eigvalsh(B,subset_by_index=[0,0])))
def positive(B,neg=False):
    # Sylvester, with arbitrary-precision fraction-free elimination.
    x=np.array(B,dtype=object)
    assert np.array_equal(x,x.T)
    y=1
    while len(x)>1:
        a=x[0,0]
        assert a>0
        z=x[1:,1:]*a-np.outer(x[1:,0],x[0,1:])
        assert not (z%y).any()
        x,y=z//y,a
    assert x[0,0]<0 if neg else x[0,0]>0
def invariant():
    V=np.zeros((15,3),dtype=np.int64)
    for i,m in enumerate(masks[2]):
        a,b=[j for j in range(6) if m&(1<<j)]
        V[i,min(b-a,6-b+a)-1]=1
    return V
def rot(t,j):
    # Input map for the local edge rotated counterclockwise by j, multiplied by 12.
    X=modes(t)
    order=[masks[t].index((m<<j)%64+(m>>(6-j))) for m in masks[t]]
    a=12*(X.T@X[order])
    b=(X*X).sum(axis=0)[:,None]
    assert not (a%b).any()
    return a//b
def direct(t):
    A,d=single(t)
    if t==0:
        assert (A==0).all()
    else:positive(1000*A-2*floor[t]*np.diag(d))
def debit(t):
    """One dimer, both endpoints, at shift tau minus the spectator floor."""
    A,d=single(t)
    B,D,E=pair(t+1)
    n=len(A)
    y=2*(tau-floor[4-t])*unit//1000
    T=unit*B-y*np.diag(D)
    assert E[0].shape==E[1].shape
    C=np.column_stack(E)
    # Numerical proposal only. Matrix below checks all channels jointly.
    Z=C.T@la.solve(T/unit,C,assume_a='pos')
    U,e,V=la.svd(Z[:n,n:])
    P=[Z[:n,:n]+(U*e)@U.T,Z[n:,n:]+(V.T*e)@V]
    P=[np.rint(((p+p.T)/12+0.001*np.eye(n))*unit).astype(np.int64) for p in P]
    assert all(-10**9<q.min() and q.max()<10**9 for q in P)
    J=la.block_diag(*P)
    M=np.block([[T,unit*C],[unit*C.T,6*J]])
    gram(M)
    # Sum the six per-direction charges on each singleton.
    X=144*unit*A
    for j in range(3):
        R=rot(t,j)
        X-=R.T@J[:n,:n]@R+R.T@J[n:,n:]@R
    X-=144*(2*price_floor[t]*unit//1000)*np.diag(d)
    if t==2:
        V=invariant()
        proj6=V@np.diag([1,1,2])@V.T
        assert np.array_equal(proj6@proj6,6*proj6)
        X-=24*(2*(300-price_floor[t])*unit//1000)*(6*np.eye(15,dtype=np.int64)-proj6)
    positive(X)
    print('dimer, local order, restored floor / 1000',t+1,len(M),price_floor[t])
def small():
    for t in range(5):
        direct(t)
        debit(t)
    assert min(price_floor[t]+price_floor[4-t] for t in (0,1))>tau
    assert price_floor[2]+300>tau
    # A dimer with no particles has no coupling and energy zero.
    B,D,_=pair(0)
    assert D.tolist()==[1] and B.tolist()==[[0]]
    # Three isolated rings totaling five particles. One may hold all five.
    A,d=single(5);positive(A-2*np.diag(d))
    from itertools import product
    g=floor+[1000]
    assert min(sum(g[b] for b in z) for z in product(range(6), repeat=3) if sum(z)==5)>tau

def edgegap():
    B,D,E=pair(3)
    gram(unit*B-(14*unit//10)*np.diag(D))
    # Q(s) >= 2(.700+.381-.553)I > I on these unnormalized columns
    assert 2*(700+floor[2]-tau)>1000

def center(p,q,upper):
    # Exact two-charge central Schur test at s=p/q.
    V=invariant()
    A,d=single(2)
    B,b,E=pair(3)
    W=V.T@A@V; g=V.T@V
    assert np.array_equal(g,np.diag([6,6,3]))
    # 9 central columns. Each arm has 3 x 256 columns.
    X0=np.kron(W,g)+np.kron(g,W)
    D0=np.kron(g,g)
    T0=np.kron(B,g)+np.kron(np.diag(b),W)
    D1=np.kron(np.diag(b),g)
    C=np.kron(E[0]@V,g)
    perm=np.arange(9).reshape(3,3).T.ravel()
    z=10**11
    assert 0<1000*p<tau*q and 0<q<=10**15
    assert np.max(abs(T0))<30000 and np.max(abs(D1))<30000
    assert np.max(abs(X0))<30000 and np.max(abs(D0))<30000
    # Q=q*T0 - 2*p*D1 uses int64 only when explicitly safe.
    assert q*(int(abs(T0).max())+2*int(abs(D1).max()))<2**63
    T=q*T0-2*p*D1
    Y=np.rint(la.solve(T.astype(float)/q,C,assume_a='pos')*z).astype(np.int64).astype(object)
    F=C.astype(object)*(q*z)
    R=F.copy()
    rows,cols=np.nonzero(T)
    for i,j in zip(rows,cols):R[i]-=int(T[i,j])*Y[j]
    U=F.T@Y+Y.T@R
    def both(M):return M+M[perm,:][:,perm]
    trial=(q*X0.astype(object)-2*p*D0.astype(object))*(z*z)-both(U)
    if upper:
        positive(trial,neg=True)
    else:
        positive(q*trial-both(R.T@R))
    print('PASS', 'upper' if upper else 'lower', p, '/', q)
if __name__=='__main__':
    small()
    edgegap()
    center(55214948525476,10**14,False)
    center(55214948525477,10**14,True)
