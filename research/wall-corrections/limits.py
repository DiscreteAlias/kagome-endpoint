"""Necessary rank of a telescoping patch correction at the target shift."""
from itertools import combinations, product

import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

if not __debug__:
    raise RuntimeError("Enable assertions")

UNIT, MU = 12000, 1518


def side(i):
    if i < 12:
        return (i+6) % 12
    if i < 16:
        return i ^ 2
    if i < 18:
        return i
    return 18 + ((i-18) ^ 2)


def check():
    shared = {16, 22, 24}
    words = np.array(sorted(sum(1 << j for j in c) for c in
                            combinations(sorted(set(range(26))-shared), 3)), dtype=np.int64)
    assert len(words) == 1771
    occ = [(words >> j) & 1 for j in range(26)]
    moved = sum(occ[i] << side(i) for i in range(26))
    P = np.searchsorted(words, moved)
    assert np.array_equal(words[P], moved) and np.array_equal(P[P], np.arange(len(P)))

    faces = [(12+b, 14+b, 16+b) for b in range(2)]
    for d, b in product(range(2), repeat=2):
        x, y, z, t = [6*d + (1-2*b)*j % 6 for j in range(4)]
        faces += [(x, y, 12+2*d+b), (y, z, 22+2*d+b), (z, t, 18+2*d+b)]

    rows, cols = [], []
    diag = MU*14//6 + ((UNIT-MU)//2)*sum(occ[18:22])
    charge6 = 3*sum(occ[18:22])-14
    for face in faces:
        n = sum(occ[i] for i in face)
        diag += UNIT//2*n*n - MU//2*n
        charge6 += 3*n
        for i, j in combinations(face, 2):
            if {i, j} & shared:
                continue
            r = np.flatnonzero(occ[i] ^ occ[j])
            rows.extend(r)
            cols.extend(np.searchsorted(words, words[r] ^ ((1 << i) + (1 << j))))
    assert np.array_equal(charge6, 4 - 3*(occ[17]+occ[23]+occ[25]))
    H = coo_matrix((np.full(len(rows), UNIT//2, dtype=np.int64), (rows, cols)),
                   shape=(len(words),)*2).tocsr() + diags(diag, dtype=np.int64)
    assert (H-H.T).nnz == 0 and (H[P][:, P]-H).nnz == 0
    assert max(np.asarray(abs(H).sum(axis=1)).ravel()) < 2_000_000

    # The numerical columns only suggest integer vectors. Enforce parity exactly.
    _, V = eigsh(H.astype(float), k=2, which='SA', tol=1e-11,
                 v0=np.random.default_rng(38).normal(size=len(words)))
    for j, (sign, shift, target) in enumerate([(-1, 1080, 2136), (1, 1356, 552)]):
        z = np.rint(10**6*V[:, j]).astype(np.int64)
        z = z+sign*z[P]
        assert max(abs(int(x)) for x in z) <= 2*10**6
        assert np.array_equal(z[P], sign*z)
        norm = sum(int(x)**2 for x in z)
        value = sum(int(x)*int(y) for x, y in zip(z, H@z))
        excess6 = sum(int(x)**2*int(c) for x, c in zip(z, charge6))
        assert norm > 0 and excess6 > 0
        assert 10*value < -target*norm
        assert 6*value + (MU-shift)*excess6 < 0
        print('PASS clamped trial, side parity', sign, 'negative from', shift, '/ 12000')
    print('PASS target requirements 0.0178 and 0.0046, orthogonal trials')


if __name__ == '__main__':
    check()
