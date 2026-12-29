"""One-excess singleton and dimer inequalities for the four-mark comparison."""
import sys
from pathlib import Path
if len(sys.argv)==2 and __name__=='__main__':
    sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from rings import single,pair
from continuum import rot,positive,invariant
import numpy as np
from scipy.linalg import solve,svd,block_diag
if not __debug__:raise RuntimeError("Enable assertions")

unit=10**8

# Target E, charge x on V and charge y on its orthogonal complement,
# each given in millionths. The charge on two marked sites is E/2.
cases=[
    (405000,272796,314911),
    (410000,272551,312273),
    (415000,272305,309618),
    (420000,272058,306948),
    (425000,271809,304261),
    (430000,271559,301558),
]

def certify(M):
    assert M.dtype==np.int64 and M.shape==(286,286)
    assert -10**12<int(M.min()) and int(M.max())<10**12
    # One-sided Schur rounding. All subsequent operations use Python integers.
    X=M.astype(object)<<32
    assert np.array_equal(X,X.T)
    while len(X)>1:
        p=X[0,0]
        assert p>0
        v=X[1:,0]
        X=X[1:,1:]-np.outer(v,v)//p
        X[np.diag_indices_from(X)]-=len(X)
    assert X[0,0]>0

def projectors():
    V=invariant()
    P6=V@np.diag([1,1,2])@V.T
    Q6=6*np.eye(15,dtype=np.int64)-P6
    assert np.array_equal(P6@P6,6*P6)
    return P6,Q6

def isolated():
    P6,Q6=projectors()
    A,d=single(2)
    assert (d==1).all()
    positive(3000000*A-381966*P6-1219000*Q6)
    # Two nonadjacent marked sites have three particles between them.
    for t in (1,3):
        A,d=single(t)
        positive(2*A-np.diag(d))
    print('PASS isolated V and orthogonal complement, and nonadjacent pairs')

def test(target,x,y):
    assert 0<target<=430000 and target%2==0 and 0<x<y<1000000
    tau=target//2
    A,d=single(2)
    B,D,E=pair(3)
    C=np.column_stack(E)
    T=unit*B-200*tau*np.diag(D)
    # Numerically propose two endpoint charges, then certify them in integers.
    Z=C.T@solve(T/unit,C,assume_a='pos')
    U,s,V=svd(Z[:15,15:])
    P=[Z[:15,:15]+(U*s)@U.T,Z[15:,15:]+(V.T*s)@V]
    P=[np.rint((p+p.T)*(unit/12)+25*np.eye(15)).astype(np.int64) for p in P]
    assert all(-10**10<int(p.min()) and int(p.max())<10**10 for p in P)
    M=np.block([[T,unit*C],[unit*C.T,6*block_diag(*P)]])
    certify(M)
    # rot returns the coordinate pullback multiplied by 12.
    X=144*(unit*A-200*x*np.diag(d))
    for h in range(3):
        R=rot(2,h)
        assert np.array_equal(R.T@R,144*np.eye(15,dtype=np.int64))
        X-=R.T@(P[0]+P[1])@R
    _,Q6=projectors()
    X-=24*200*(y-x)*Q6
    positive(X)
    print('PASS',target,'V',x,'orthogonal',y,'pair',tau,
          'remaining P2 costs',target-x,target-y)

if __name__=='__main__':
    isolated()
    for row in cases:test(*row)
