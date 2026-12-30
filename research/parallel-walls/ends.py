"""Two consecutive open patches admit a negative trial at full parallel hopping."""
from itertools import combinations, product

import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

from parallel import UNIT, MU


def trial():
    # Use only the private spins of one patch. The three spins shared
    # with the opposite patch, at end zero, stay in vacuum.
    shared = {16, 22, 24}
    words = np.array([sum(1 << i for i in t) for t in
                      combinations(sorted(set(range(26))-shared), 3)], dtype=np.int64)
    assert len(words) == 1771
    ix = {int(w): j for j, w in enumerate(words)}
    faces = [(12+b, 14+b, 16+b) for b in range(2)]
    for d, b in product(range(2), repeat=2):
        v = [6*d + (1-2*b)*j % 6 for j in range(4)]
        for j, k in enumerate([12, 22, 18]):
            faces.append((v[j], v[j+1], k+2*d+b))
    occupancy = np.array([(words >> i) & 1 for i in range(26)])
    diag = 14*MU//6 + (UNIT-MU)//2*sum(occupancy[18:22])
    r, c, a, p = [], [], [], []
    for face in faces:
        n = sum(occupancy[i] for i in face)
        diag += UNIT//2*n*n - MU//2*n
        for i, j in combinations(face, 2):
            if i in shared or j in shared:
                continue
            for h in np.flatnonzero(occupancy[i] ^ occupancy[j]):
                r.append(h)
                c.append(ix[int(words[h]) ^ (1 << i) ^ (1 << j)])
                a.append(UNIT//2 if max(i,j) < 22 else 0)
                p.append(UNIT//2 if max(i,j) >= 22 else 0)
    B = coo_matrix((a, (r,c)), shape=(len(words),)*2).tocsr() + diags(diag, dtype=np.int64)
    P = coo_matrix((p, (r,c)), shape=(len(words),)*2).tocsr()
    for rate in (.93, 1.):
        _, V = eigsh(B+rate*P, k=1, which='SA',
                     v0=np.random.default_rng(36).normal(size=len(words)))
        z = np.rint(1000000*V[:,0]).astype(np.int64)
        assert max(abs(int(x)) for x in z) <= 1000000
        mass = sum(int(x)**2 for x in z)
        energy = sum(int(x)*int(y) for x, y in zip(z, B@z))
        hop = sum(int(x)*int(y) for x, y in zip(z, P@z))
        assert mass > 0 and hop < 0
        if rate == .93:
            assert 100*energy+93*hop < 0
        else:
            assert energy+hop < -210*mass
    print("PASS negative end trial from 93% through full hopping")
    print("PASS two open patches below -0.035 at full hopping")


if __name__ == "__main__":
    trial()
