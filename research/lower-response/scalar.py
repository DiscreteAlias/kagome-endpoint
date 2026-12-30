"""Integer trials for the scalar Schur obstruction. Run with assertions enabled."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh, LinearOperator

if not __debug__:
    raise RuntimeError('Use Python assertions')

edges = [(0,1,0), (0,2,1), (1,2,2), (1,3,1), (2,3,0)]
sign = np.array([1,-1,1,-1,1,-1], dtype=np.int64)


def dot(x, y):
    return sum(int(a)*int(b) for a,b in zip(x, y))


class Cluster:
    """Physical occupation basis. The sparse matrix is twice the cost."""
    def __init__(self, n, m):
        self.n = n
        bonds = [(i,j,h) for i,j,h in edges if j < n]
        self.words = [sum(1 << p for p in I)
                      for I in combinations(range(6*n+len(bonds)),m)]
        self.index = ix = {w:i for i,w in enumerate(self.words)}
        bridges = [[0]*6 for _ in range(n)]
        for k,(i,j,h) in enumerate(bonds):
            bridges[i][h] = bridges[j][(h+3)%6] = 1 << (6*n+k)
        r, c, v = [], [], []
        self.groups = []
        for i in range(n):
            ring = [1 << (6*i+h) for h in range(6)]
            mask = sum(ring)+sum(bridges[i])
            self.groups.append(np.array([[ix[w^ring[0]^z] for z in ring]
                                         for w in self.words if w&mask == ring[0]],
                                        dtype=np.int64).reshape(-1,6))
            for h in range(6):
                sites = ring[h], ring[(h+1)%6], bridges[i][h]
                for p,w in enumerate(self.words):
                    count = (w&sum(sites)).bit_count()
                    if count:
                        r.append(p); c.append(p); v.append(count**2)
                        for a,b in combinations(sites,2):
                            if b and bool(w&a) != bool(w&b):
                                r.append(p); c.append(ix[w^a^b]); v.append(1)
        self.H = csr_matrix((np.array(v, dtype=np.int64),(r,c)),
                            shape=(len(ix),len(ix)))
        assert (self.H-self.H.T).nnz == 0
        assert self.H.sum(axis=1).max() <= 54*n

    def project(self,x):
        # Integer version is 6^n times projection to all n centers marked.
        exact = (x.dtype == np.int64)
        y = x.copy()
        for G in self.groups:
            z = (y[G] @ sign)[:,None] * sign
            if exact:
                assert np.max(np.abs(y)) < 10**12
                y *= 6
                y[G] -= z
            else:
                y[G] -= z/6
        return y

    def cost(self,y):
        assert np.max(np.abs(y)) < 10**12
        assert all(not np.any(y[G]@sign) for G in self.groups)
        return Q(dot(y,self.H@y),2*dot(y,y))

    def low(self, bound):
        # Only the candidate depends on the floating solve.
        P = self.project
        def f(x):
            z = P(x)
            return P(self.H@z)+20*(x-z)
        A = LinearOperator(self.H.shape, matvec=f, dtype=np.float64)
        seed = np.random.default_rng(27).normal(size=len(self.words))
        _, V = eigsh(A,k=1,which='SA',v0=seed,tol=1.e-8)
        assert np.isfinite(V).all() and np.max(np.abs(V)) < 2
        y = P(np.rint(10**6*V[:,0]).astype(np.int64))
        e = self.cost(y)
        assert e < Q(bound)
        print('PASS fixed support', self.n, 'particles', self.words[0].bit_count(),
              'order', len(y), 'cost <', bound)


def proposals():
    # Neutral singleton opens to the same state on each of six dimers.
    a = Cluster(2,2)
    x = np.zeros(len(a.words), dtype=np.int64)
    for j in range(6):
        x[a.index[(1<<12)+(1<<(6+j))]] = sign[j]
    assert a.cost(x) == Q(4,3)
    p = a.project(a.H@x)-96*x    # 72 (PHP-4/3)x
    for den,l,h in [(2,'.878','.899'),(4,'.966','1.080')]:
        y = 72*den*x-p
        lam = Q(dot(x,y)**2,dot(x,x)*dot(y,y))
        assert lam > Q(l) and a.cost(y) < Q(h)
        print('PASS neutral, denominator',den,'squared coupling >',l,'cost <',h)

    # Charge one. The six rotated openings are orthogonal for fixed input center.
    a = Cluster(1,2)
    b = Cluster(2,3)
    for weights in [(11284,-29541,36515),(1,1,1)]:
        z = np.array([weights[min(j-i,6-(j-i))-1] for i,j in combinations(range(6),2)],
                     dtype=np.int64)
        y = np.zeros(len(b.words),dtype=np.int64)
        for k,w in enumerate(a.words):
            for j in range(6):
                y[b.index[w+(1<<(6+j))]] = z[k]*sign[j]
        w = b.H@y
        w[np.array(b.words)<(1<<12)] = 0
        coupling = Q(6*dot(w,w),4*dot(y,y))
        if weights[0] == 1:
            assert coupling/b.cost(w) > Q('.53')
            # The remaining ring amplitude has no reference component.
            assert dot([w[b.index[(1<<12)+(1<<j)+(1<<6)]] for j in range(6)],sign)==0
            print('PASS bright charge opening, return > .53')
        else:
            e = Q(dot(z,a.H@z),2*dot(z,z))
            assert e < Q('.382') and coupling > Q('.152') and b.cost(w) < Q('2.11')
            print('PASS charge one, cost < .382, squared coupling > .152, output < 2.11')
    for n,m,u in [(2,2,'.339'),(2,3,'.720'),(3,3,'.346'),(4,4,'.375')]:
        Cluster(n,m).low(u)


def limits():
    c = Q('.382')
    def upper(t):
        if t == 2:
            return Q('.720')
        return c+min(a*Q('.375')+b*Q('.346')+d*Q('.339')
                     for b in range(4) for d in range(3)
                     for a in [(t-1-3*b-2*d)//4]
                     if a>=0 and 4*a+3*b+2*d==t-1)

    def lower(t,b,l,h):
        n = t-1-b
        D = lambda i: 2*(n-i)+i*h+c
        L = lambda i: l*(n-i)*(i+1)
        Z = D(b+1)
        if n>b+1:
            Z -= L(b+1)/D(b+2)
        assert Z>0
        return L(b)/Z+Q('.152')/(2*(n-b)+b*h+Q('2.11'))

    gaps = []
    for t in range(2,201):
        f = max(lower(t,b,l,h) for b in range(t//2)
                for l,h in [(Q('.878'),Q('.899')),(Q('.966'),Q('1.08'))])
        u = upper(t)
        assert f > u
        gaps.append((f-u,t))
        if t<=8:
            print('t',t, 'upper <=',float(u), 'lower >', (10**6*f // 1)/10**6)
    assert min(gaps)[0]>Q('.001')
    print('PASS all 2..200, smallest separation > .001 at',min(gaps)[1])
    # A positive quadratic in x=t-200 for the remaining cases.
    def gap(t):
        m = Q(t-1,3)
        return Q('.878')*m*m-(Q('.094')*t+Q('.49'))*(2*(m+Q(1,3))+Q('.899')*(m+1)+c)
    g = [gap(t) for t in (200,201,202)]
    k = (g[2]-2*g[1]+g[0])/2
    assert min(g[0],g[1]-g[0]-k,k)>0
    print('PASS unbounded t by positive coefficients')


if __name__ == '__main__':
    proposals()
    limits()
