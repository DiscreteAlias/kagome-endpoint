"""Exact negative subspaces on the unreduced wall patch and its reduction."""
from itertools import combinations, product
import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

if not __debug__:
    raise RuntimeError("Enable assertions")

# Site order is that of full-walls. In the reduced version the four
# deeper spins disappear and the parallel spins move from 22..25 to 18..21.
SIGNS = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
UNIT = 12000


def patch(count, n, mu, deep):
    words = np.array(sorted(sum(1 << i for i in c) for c in combinations(range(n), count)),
                     dtype=np.int64)
    occ = [(words >> i) & 1 for i in range(n)]
    assert mu % 6 == 0 and deep % 2 == 0
    diag = np.full(len(words), mu*14//6, dtype=np.int64)
    if n == 26:
        diag += (UNIT-mu)//2 * sum(occ[18:22])
    faces = [(UNIT, (12+b, 14+b, 16+b)) for b in range(2)]
    for d, b in product(range(2), repeat=2):
        x, y, z, t = [6*d + (1-2*b)*j % 6 for j in range(4)]
        faces += [(UNIT, (x, y, 12+2*d+b)), (UNIT, (y, z, n-4+2*d+b))]
        faces += [(UNIT, (z, t, 18+2*d+b))] if n == 26 else [(deep, (z, t))]
    rows, cols, values = [], [], []
    for weight, face in faces:
        m = sum(occ[i] for i in face)
        diag += (UNIT//2)*m*(m-1) + ((weight-mu)//2)*m
        for i, j in combinations(face, 2):
            hits = np.flatnonzero(occ[i] ^ occ[j])
            rows.append(hits)
            cols.append(np.searchsorted(words, words[hits] ^ (1 << i) ^ (1 << j)))
            values.append(np.full(len(hits), weight//2, dtype=np.int64))
    A = coo_matrix((np.concatenate(values), (np.concatenate(rows), np.concatenate(cols))),
                   shape=(len(words),)*2).tocsr()+diags(diag, dtype=np.int64)
    assert (A-A.T).nnz == 0
    assert np.asarray(abs(A).sum(axis=1)).max() < 1900000

    def move(i, side, end):
        if i < 12:
            d, j = divmod(i, 6)
            return 6*(d ^ side) + (1-2*end)*j % 6
        if i < 16:
            return i ^ (2*side + end)
        if i < 18:
            return i ^ end
        return 18 + ((i-18) ^ (2*side + end))

    G = []
    for side, end in product(range(2), repeat=2):
        moved = sum(occ[i] << move(i, side, end) for i in range(n))
        perm = np.searchsorted(words, moved)
        assert np.array_equal(words[perm], moved)
        assert (A[perm][:, perm]-A).nnz == 0
        G.append(perm)
    return A, G


def test(A, G, side, end, width):
    keep = np.flatnonzero(np.minimum.reduce(G) == G[0])
    rows = np.concatenate([g[keep] for g in G])
    cols = np.tile(np.arange(len(keep)), 4)
    U = coo_matrix((np.repeat([1, end, side, side*end], len(keep)), (rows, cols)),
                   shape=(len(G[0]), len(keep))).tocsr()
    d = U.power(2).sum(axis=0).A1
    V = U[:, d > 0] @ diags(1/np.sqrt(d[d > 0]))
    B = V.T @ A @ V
    _, T = eigsh(B, k=width, which='SA', v0=np.random.default_rng(81).normal(size=B.shape[0]),
                 tol=1e-8)
    Y = np.rint(10**6*T/np.sqrt(d[d > 0, None])).astype(np.int64)
    assert abs(Y.astype(object)).max() <= 1000000
    X = U[:, d > 0] @ Y
    assert abs(X.astype(object)).max() <= 4000000
    assert np.array_equal(X[G[1]], end*X) and np.array_equal(X[G[2]], side*X)
    M = -X.T.astype(object) @ (A @ X).astype(object)
    assert (M == M.T).all() and (2*M.diagonal() > abs(M).sum(axis=1)).all()


def main():
    for q, dims in [(3, [3, 2, 4, 2]), (4, [4, 2, 3, 3]), (5, [2, 1, 1, 1])]:
        A, G = patch(q, 26, 1518, UNIT)
        A = A + diags(np.full(A.shape[0], 6*q-14, dtype=np.int64), dtype=np.int64)
        for (side, end), width in zip(SIGNS, dims):
            test(A, G, side, end, width)
        print('PASS physical count', q, 'negative dimensions at least', *dims, flush=True)
    deep = 5136
    assert 2*deep*(UNIT-1512) >= UNIT*(UNIT-3024)
    A, G = patch(5, 22, 1512, deep)
    for (side, end), width in zip(SIGNS, [2, 1, 1, 1]):
        test(A, G, side, end, width)
    print('PASS reduced count five negative dimensions at least 2 1 1 1', flush=True)
    A, G = patch(5, 26, 1248, UNIT)
    test(A, G, -1, 1, 1)
    print('PASS physical count five negative at 0.104', flush=True)
    deep = 5334
    assert 2*deep*(UNIT-1200) >= UNIT*(UNIT-2400)
    A, G = patch(5, 22, 1200, deep)
    test(A, G, -1, 1, 1)
    print('PASS reduced count five negative at 0.100', flush=True)


if __name__ == '__main__':
    main()
