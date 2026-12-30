"""A negative full-hopping Rayleigh quotient on three consecutive open patches."""
from itertools import product, combinations

import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

if not __debug__:
    raise RuntimeError("Enable Python assertions")

UNIT, MU = 12000, 1518


def trial():
    # One whole endpoint, including both triples of connecting spins.
    w = np.array(sorted(sum(1 << j for j in c) for c in combinations(range(26),3)),
                 dtype=np.int64)
    assert len(w) == 2600
    occ = [(w >> i) & 1 for i in range(26)]
    faces = [(12+b, 14+b, 16+b) for b in range(2)]
    for d,b in product(range(2), repeat=2):
        x,y,z,t = [6*d+(1-2*b)*j % 6 for j in range(4)]
        faces += [(x,y,12+2*d+b), (y,z,22+2*d+b), (z,t,18+2*d+b)]
    diag = 14*MU//6 + ((UNIT-MU)//2)*sum(occ[18:22])
    rows, cols = [], []
    for f in faces:
        n = sum(occ[i] for i in f)
        diag += (UNIT//2)*n**2 - (MU//2)*n
        for i,j in combinations(f,2):
            r = np.flatnonzero(occ[i] ^ occ[j])
            rows.extend(r)
            cols.extend(np.searchsorted(w, w[r] ^ ((1 << i) + (1 << j))))
    A = coo_matrix((np.full(len(rows), UNIT//2, dtype=np.int64), (rows, cols)),
                   shape=(len(w),)*2).tocsr() + diags(diag, dtype=np.int64)
    # The center uses two alternating rings, otherwise empty private spins.
    D = ((UNIT-MU)//2)*(occ[16]+occ[22]+occ[24]) + UNIT//3*(occ[22]+occ[24])
    _,V = eigsh(A.astype(float)+1.10*diags(D,dtype=float), k=1, which='SA',
                tol=1e-10, v0=np.random.default_rng(37).standard_normal(len(w)))
    z = np.rint(V[:,0]*10**6).astype(np.int64)
    assert np.max(abs(z)) <= 10**6
    Z = sum(int(x)**2 for x in z)
    H = sum(int(x)*int(y) for x,y in zip(z,A@z))
    M = (MU//3)*Z + 2*sum(int(x)**2*int(y) for x,y in zip(z,D))
    assert Z > 0 and H < 0 < M
    # Pair of endpoints and center, and the limiting weight ratio.
    assert 2*H+M < -117*Z
    assert 2*H*1000+1185*M < 0
    print("PASS three open patches below -0.00975, weighted center through 1.185")


if __name__ == '__main__':
    trial()
