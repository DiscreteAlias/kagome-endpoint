"""Integer verification with both side parities tilted at full wall hopping."""
from pathlib import Path
import sys

import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.linalg import cholesky
from scipy.sparse.linalg import eigsh

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'full-walls'))
import full
from full import UNIT, DEN, SCALE, RES, positive, local_positive
from proof import symmetry

if not __debug__:
    raise RuntimeError('Enable assertions')

assert (UNIT, DEN, SCALE, RES) == (12000, 3*10**12, 10**6, 10**9)
BINARY, CASE = sys.argv[1], int(sys.argv[2])
COUNTS = (2, 3, 4)
FLOORS, CAP, GAIN, LOSS = {
    35: ([980, 560, 348, 696, 1320, 372], 2892, 9, 252),
    30: ([840, 480, 288, 612, 1140, 480], 2160, 12, 216),
}[CASE]
full.MU = 12*CASE
full.DEEP = 2*((UNIT*(UNIT-2*full.MU))//(4*(UNIT-full.MU)))
assert full.DEEP % 2 == 0 and 2*full.DEEP*(UNIT-full.MU) <= UNIT*(UNIT-2*full.MU)
assert 14*full.MU % 6 == 0 and 14*full.MU//6 == FLOORS[0]
assert FLOORS[1] == FLOORS[0]-full.MU
assert min(FLOORS) > GAIN


def a(q):
    return FLOORS[min(q, 5)]


def extension(words, V):
    row, site = np.nonzero(((words[:, None] >> np.arange(22)) & 1) == 0)
    out, indices = np.unique(words[row] | (1 << site), return_inverse=True)
    assert len(out) == 26334
    m = V.shape[1]
    cols = m*site[:, None] + np.arange(m)
    W = coo_matrix((V[row].ravel(), (np.repeat(indices, m), cols.ravel())),
                   shape=(len(out), 22*m)).tocsr()
    G = (W.T @ W).toarray()
    assert G.dtype == np.int64
    local_positive(BINARY, CAP*(DEN//UNIT)*np.eye(len(G), dtype=np.int64)-3*G)
    t = 5*a(4)-a(0)-CAP
    for q in range(5, 11):
        assert 20*a(0)+q*(t-4*a(0)) >= 20*a(q)
    for q in range(11, 23):
        assert (2*q-6-14)*UNIT+a(0)-q*full.MU >= a(q)
    print('PASS removal and high counts, Gram order', len(G), flush=True)


def factors(q, sectors, lines):
    if q < 4:
        left, right = map(int, next(lines).split())
        assert min(left, right) > 0 and left+right <= 32
        output = []
        for i, (_, d, _) in enumerate(sectors):
            Z = np.zeros((len(d), left+right), dtype=np.int64)
            cols = slice(0, left) if i < 2 else slice(left, None)
            for r in range(len(d)):
                values = list(map(int, next(lines).split()))
                assert len(values) == (left if i < 2 else right)
                assert max(map(abs, values)) < 600000
                Z[r, cols] = values
            output.append(Z)
        return output
    # In sector four each column is a single parity in both reflections.
    blocks = []
    for U, d, T in sectors:
        r = diags(1/np.sqrt(d))
        H = r @ T @ r / UNIT
        e, V = eigsh(H, k=16, which='SA', tol=1e-11,
                     v0=np.random.default_rng(111).normal(size=len(d)))
        stop = a(q)/UNIT + .0001
        keep = e < stop
        Y = (r @ V[:, keep])*np.sqrt(stop-e[keep])[None, :]
        blocks.append(np.rint(SCALE*Y).astype(np.int64))
    ends = np.cumsum([0]+[Y.shape[1] for Y in blocks])
    return [np.pad(Y, ((0, 0), (ends[i], ends[-1]-ends[i+1])))
            for i, Y in enumerate(blocks)]


def patches():
    F, sides = {}, {}
    lines = iter((HERE / f'modes-{CASE}.txt').read_text().splitlines())
    for q in COUNTS:
        A, words = full.block(q)
        sectors = []
        for U in symmetry(words, 22):
            d = np.asarray(U.power(2).sum(axis=0)).ravel()
            assert 1 <= min(d) and max(d) <= 4
            sectors.append((U, d, U.T @ A @ U))
        assert len(sectors) == 4
        Zs = factors(q, sectors, lines)
        assert len(Zs) == 4 and 0 < Zs[0].shape[1] <= 32
        present = np.array([Z.any(0) for Z in Zs])
        plus = present[0] | present[1]
        minus = present[2] | present[3]
        assert (plus ^ minus).all()
        sides[q] = np.where(plus, 1, -1)
        V = np.zeros((len(words), len(plus)), dtype=np.int64)
        for (U, d, T), Z in zip(sectors, Zs):
            assert abs(Z.astype(object)).max() <= 600000
            V += U @ Z
            B = T.toarray()
            B.flat[::len(B)+1] -= a(q)*d
            assert abs(B).max() < 600000
            X = d[:, None]*Z
            local_positive(BINARY, (DEN//UNIT)*B+3*(X @ X.T))
        assert all(sum(int(v)**2 for v in col) < SCALE**2 for col in V.T)
        if q == 4:
            assert (present.sum(0) == 1).all()
            extension(words, V)
        else:
            for i in (0, 2):
                assert np.any(Zs[i] @ Zs[i+1].T)
        mask = sum(((words >> j) & 1) << i for i, j in enumerate((16, 18, 20)))
        for s in range(8):
            if s.bit_count() <= q:
                F[q, s] = V[mask == s]
        print('PASS patch', q, 'side widths', plus.sum(), minus.sum(), flush=True)
    assert next(lines, None) is None
    return F, sides


def reflect(s):
    return (s & 1) | ((s & 2) << 1) | ((s & 4) >> 1)


def compression(F, sides):
    # Twice the projection onto private parity u in the shared-pattern rows.
    X, rank = {}, {}
    for l in range(5):
        keys = [(q, s) for q, s in F if q-s.bit_count() == l]
        for u in (1, -1):
            vs, select = [], []
            for q, s in keys:
                if s > reflect(s):
                    continue
                cols = np.flatnonzero((s != reflect(s)) | (sides[q] == u))
                v = F[q, s] + u*F[q, reflect(s)]*sides[q]
                vs.append(v[:, cols])
                select.append((q, s, cols))
            V = np.column_stack(vs)
            if V.shape[0] <= V.shape[1]:
                Z = V*(RES//(2*SCALE))
            else:
                G = V.T @ V
                B = cholesky(G.astype(float)/(4*SCALE**2) + np.eye(len(G))*1e-7)
                Z = np.rint(RES*B).astype(np.int64)
                assert abs(Z.astype(object)).max() < RES
                R = Z.T.astype(object) @ Z-G.astype(object)*(RES//(2*SCALE))**2
                assert (2*R.diagonal() > abs(R).sum(axis=1)).all()
            rank[l, u] = len(Z)
            for q, s, cols in select:
                Y = np.zeros((len(Z), len(sides[q])), dtype=np.int64)
                Y[:, cols] = Z[:, :len(cols)]
                X[q, s, u] = Y
                if s != reflect(s):
                    X[q, reflect(s), u] = u*sides[q]*Y
                Z = Z[:, len(cols):]
            assert Z.shape[1] == 0
    return X, rank


def diagonal(F, sides):
    grams = {key: (A.T @ A).astype(object) for key, A in F.items()}
    blocks = {}
    for q in COUNTS:
        I = np.eye(len(sides[q]), dtype=object)
        B = (a(q)+LOSS)*(DEN//UNIT)*I - 3*sum(G for (p, s), G in grams.items() if p == q)
        positive(BINARY, B)
        for l in range(6):
            T = DEN*I
            for (p, s), G in grams.items():
                if p == q:
                    denom = a(q)+a(l+s.bit_count())-2*GAIN
                    T = T+((-3*UNIT)*G)//denom
            T = T-8*len(T)*I
            positive(BINARY, T.copy())
            blocks[q, l] = T
    print('PASS oriented endpoints and private complements', flush=True)
    return blocks


def pair(F, sides):
    X, rank = compression(F, sides)
    blocks = diagonal(F, sides)
    for n in range(2, 9):
        sizes = []
        for h in (1, -1):
            items = []
            size = 0
            for q in COUNTS:
                if not 0 <= n-q <= 4:
                    continue
                for side in (1, -1):
                    cols = np.flatnonzero(sides[q] == side)
                    private = h*side
                    width = len(cols)*rank[n-q, private]
                    items.append((q, private, cols, slice(size, size+width)))
                    size += width
            assert 1 <= size <= 2600
            sizes.append(size)
            D = np.zeros((size, size), dtype=object)
            C = np.zeros_like(D)
            for q, u, i, I in items:
                H = blocks[q, n-q][np.ix_(i, i)]
                D[I, I] = np.kron(H, np.eye(rank[n-q, u], dtype=np.int64))
                for p, v, j, J in items:
                    denom = a(q)+a(p)-2*GAIN
                    for s in range(8):
                        if s.bit_count()+n != q+p or (q, s) not in F or (p, s) not in F:
                            continue
                        A = X[q, s, v][:, i].T.astype(object)
                        B = X[p, s, u][:, j].astype(object)
                        T = A[:, None, None, :]*B[None, :, :, None]
                        C[I, J] += ((3*UNIT)*T//(denom*(RES//SCALE)**2)).reshape(
                            I.stop-I.start, J.stop-J.start)
            D.flat[::size+1] -= 3*size
            for sign in (-1, 1):
                positive(BINARY, D+sign*C)
        print('PASS both side parities and both signs at count', n, 'orders', *sizes, flush=True)


if __name__ == '__main__':
    print('Shift in thousandths', CASE, 'deep coefficient', full.DEEP, flush=True)
    pair(*patches())
