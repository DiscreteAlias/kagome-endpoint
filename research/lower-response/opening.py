"""Test the first two mark openings without assuming an upper cutoff."""
from pathlib import Path
import sys
from fractions import Fraction as Q
root=Path(__file__).resolve().parents[1]/"matched-cutoffs"
sys.path[:0]=[str(root),str(root/"four")]
import numpy as np
from rings import modes,lower,single,pair
from scipy.linalg import solve,svd,block_diag
from continuum import rot,positive
from two_price import unit,certify
if not __debug__:
    raise RuntimeError("Enable assertions")


def gram(dimer):
    # 24 times the Gram upper bound. If there are two possible parents,
    # count this output twice. Test both types of occupied-edge graph.
    blocks=[]
    for m in range(1+int(dimer)):
        for l in range(4-m):
            r=3-l-m
            def factors(z,h):
                W=modes(z,m!=0)
                U=W.T@W
                if z==1 and m:
                    assert U[0,0]==6
                    U[0,0]*=2  # Old bridge and spectator in the reference.
                Y=np.zeros_like(U)
                T=np.zeros_like(U)
                if z:
                    for j in range(6):
                        if dimer and j==h: continue
                        J=lower(z,j)@W
                        Y+=J.T@J
                        if not m and z==2:
                            u=J.T@np.array([1,-1,1,-1,1,-1])
                            # No old bridge, actor ends in the reference.
                            T+=np.outer(u,u)
                return U,6*Y+T
            a,b=factors(l,0)
            c,d=factors(r,3)
            blocks.append(np.kron(a,d)+np.kron(b,c))
    return block_diag(*blocks)
A,_=single(2)
B,D,E=pair(3)
C=np.column_stack(E)
G24=gram(True)
def separated():
    H=[];d=[]
    for l in range(4):
        a,b=single(l)
        c,e=single(3-l)
        H.append(np.kron(a,np.diag(e))+np.kron(np.diag(b),c))
        d.extend(np.kron(b,e))
    return block_diag(*H),np.array(d),gram(False)
def price(T):
    Z=C.T@solve(T,C,assume_a='pos')
    U,s,V=svd(Z[:15,15:])
    return [Z[:15,:15]+(U*s)@U.T,Z[15:,15:]+(V.T*s)@V]

def two_to_three():
    # B is doubled cost. Subtract 2*(.1995 I + .45 G), using 24G.
    a=199500
    T=unit*B-200*a*np.diag(D)-3750000*G24
    P=price(T/unit)
    P=[np.rint((p+p.T)*(unit/12)+25*np.eye(15)).astype(np.int64) for p in P]
    assert all(-10**10<int(p.min()) and int(p.max())<10**10 for p in P)
    certify(np.block([[T,unit*C],[unit*C.T,6*block_diag(*P)]]))
    X=144*(unit*A-200*a*np.eye(15,dtype=np.int64))
    for h in range(3):
        R=rot(2,h)
        assert np.array_equal(R.T@R,144*np.eye(15,dtype=np.int64))
        X-=R.T@(P[0]+P[1])@R
    positive(X)
    H,d,g=separated()
    # Remove a common factor before checking by exact elimination.
    positive(10000*H-3990*np.diag(d)-375*g)
    print('PASS K2 >= .1995 I + .45 C23* C23')
    a,b,l,s=map(Q,('.1995','.45','.1261','.72'))
    c=4*b*(a-l)
    assert c==Q('.13212') and c/(1+c)>Q('.1167')
    t=(2*s-s*s)*a
    assert (t-l)/(t+s/(b*(2-s)))>Q('.0402')
    print('PASS mass past two marks > 4.02% at .1261, > 11.67% in minimizing limit')


def one_to_two():
    # 24 times the matrix of the squared physical opening. Use scale
    # 144 throughout to clear the squared ring weights as well.
    S=np.zeros((15,15),dtype=object)
    for h in range(3):
        _,d,F=pair(3,h)
        assert np.all(144%d==0)
        X,Y=F.astype(object)
        J=(144//d).astype(object)
        R=(X.T*J)@Y
        assert np.all(R%144==0)
        R=R//144
        assert np.array_equal(R@R.T@R,64*R)
        S+=(X.T*J)@X+(Y.T*J)@Y+18*(R@R.T+R.T@R)
    L=5000*A.astype(object)-1261*np.eye(15,dtype=object)
    positive(L)
    # (A/2 - .1261 I)^2 > .425 * C12* C12
    positive(24*144*1000*(L@L)-425*10**8*S)
    print('PASS squared singleton equation at .1261, P2 >= .425 P1 in the limit')


if __name__=='__main__':
    two_to_three()
    one_to_two()
