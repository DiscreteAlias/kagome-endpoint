"""Signed midpoint comparison. All acceptance tests use integers or fractions."""
from midpoint import (C, D, N, P, F, bit, den, density, directions, jump,
                      nodes, row, valid)

if not __debug__:
    raise RuntimeError("Enable assertions")

cut,tail=-20,22

def determinant(A):
    if not A:
        return 1
    return sum((-1)**j * a * determinant([r[:j]+r[j+1:] for r in A[1:]])
               for j,a in enumerate(A[0]))

def tail_test():
    assert min(k for T in D.values() for k in T)>=cut
    assert max(k for T in D.values() for k in T)<tail
    assert max(k for T in N.values() for k in T)<tail
    assert max(2*h+1 for i,p,h,e in C)<tail
    assert all(den(0,p,tail)==den(1,p,tail)>0 for p in P)
    for p in P:
        for e in range(7):
            assert jump(0,p,e,tail)==jump(1,p,e,tail)
            if e<6:
                assert jump(0,p,e,tail)<0
    for d in range(cut-2,tail+2):
        for i in (0,1):
            for p in P:
                for e,(x,y) in enumerate(directions[:6]):
                    r=p^bit(e)
                    f=d+(2*i-1)*x
                    assert jump(i,p,e,d)==jump(i,r,(e+3)%6,f)
                    if not (den(i,p,d)*den(i,r,f)):
                        assert jump(i,p,e,d)==0

    A=[[0]*4 for p in P]
    B=[den(0,p,tail) for p in P]
    for p in P:
        for e in range(7):
            A[p][p^bit(e)]+=jump(0,p,e,tail)
    assert all(A[p][q]==A[q][p] for p in P for q in P)
    U=F(sum(map(sum,A)),2*sum(B))
    assert U==F(394870147303365036853936299698747003,
                3131596376311905945860369039775484002)

    def ratios(t,sign):
        M=[[a-(t*B[p] if q==p else 0) for q,a in enumerate(r)]
           for p,r in enumerate(A)]
        assert sign*determinant(M)>0
        T=[r[1:] for r in M[1:]]
        assert all(determinant([r[:a] for r in T[:a]])>0 for a in range(1,4))
        z=determinant(T)
        out=[F(1)]
        for j in range(3):
            L=[r[:j]+[-A[i+1][0]]+r[j+1:] for i,r in enumerate(T)]
            out.append(F(determinant(L),z))
        return out

    lo=F(25218456160913,10**14)
    hi=lo+F(1,10**14)
    a,b=ratios(lo,1),ratios(hi,-1)
    assert all(0<x<=y for x,y in zip(a,b)) and hi<2*U
    print('Twice the optimized packet energy is in (0.25218456160913, 0.25218456160914)')
    return lo,hi,a,b

def propose(A,b):
    """Numerical proposal only. Rows are diagonally scaled, with small bandwidth."""
    n=len(b)
    for i,r in enumerate(A):
        for j in range(i+1,n):
            if A[j][i]:
                c=A[j][i]/r[i]
                for k in range(i+1,n):
                    A[j][k]-=c*r[k]
                b[j]-=c*b[i]
    for i in reversed(range(n)):
        b[i]=(b[i]-sum(A[i][j]*b[j] for j in range(i+1,n)))/A[i][i]
    return [F(round(x*10**12),10**12) for x in b]

def test(lo,hi,a,b):
    S=[w for d in range(cut,tail) for w in nodes(d)]
    indices={w:i for i,w in enumerate(S)}
    assert len(S)==len(indices)
    # Exact negative and positive diagonal corrections in physical H.
    V=[(F(z,2*row(*w)[0]),w,y) for w in S for y,z in density(*w).items()]
    m,w,y=min(V)
    assert (w,y)==((3,1,1),0)
    assert F(-32366939,10**9)<m<F(-32366938,10**9)
    n,t,u,_=row(*w)
    assert F(346632808,10**8)<F(t,2*n)<F(346632809,10**8)
    assert F(343396114,10**8)<F(t+u,2*n)<F(343396115,10**8)
    assert max(V)[0]>F(1,5)
    print('Most negative contact correction in (-0.032366939, -0.032366938)')
    # Work with doubled energy. Add (1/3) for d<=4 to the
    # desired physical lower bound and use 33 times the negative part.
    def diagonal(w):
        n,t,u,edges=row(*w)
        return t+33*u-n*(2*hi+(F(2,3) if w[2]<=4 else 0))

    A=[[0.]*len(S) for _ in S]
    rhs=[1e-6]*len(S)
    for i,w in enumerate(S):
        n,_,_,edges=row(*w)
        A[i][i]=float(diagonal(w)/n)
        for t,z in edges.items():
            if t in indices:
                A[i][indices[t]]-=z/n
            else:
                p,q,d=t
                assert d==tail
                rhs[i]+=z/n*float(b[p]*b[q])
    proposal=propose(A,rhs)
    weights=dict(zip(S,proposal))
    for p,q,d in nodes(tail):
        weights[p,q,d]=b[p]*b[q]

    slack=[]
    for w in S:
        x=weights[w]
        n,t,u,edges=row(*w)
        assert x>0
        if w[2]==tail-1:
            assert x<=a[w[0]]*a[w[1]]
        for r,z in edges.items():
            assert valid(*r) and z>0 and row(*r)[3][w]==z
        margin=diagonal(w)*x-sum(z*weights[r] for r,z in edges.items())
        assert margin>n*F(9,10**7)
        slack.append(margin/n)
    print('Verified',len(S),'strict inequalities from d =',min(d for p,q,d in S),
          'through',tail-1,'and the comparison at the infinite tail')
    print('PASS   H >= threshold + (1/3) P[d <= 4] + 32 V_minus')

if __name__=='__main__':
    test(*tail_test())
