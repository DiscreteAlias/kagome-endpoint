"""Occupation-dependent test of coherent parallel hopping at a kagome wall."""
from itertools import combinations
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import cholesky
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'coupled-walls'))
from proof import UNIT, MU, DEN, SCALE, geometry, symmetry, local_positive

if not __debug__:
    raise RuntimeError("Enable Python assertions")

assert (UNIT, MU, DEN, SCALE) == (12000, 1518, 3*10**12, 10**6)
DISCOUNT = 5040
LOW = 3000
HIGH = 960
GAIN = 12
AUX = {3: -270, 4: 420, 5: 2160}
RES = 10**9


def floor(q):
    return LOW if 2 <= q <= 4 else HIGH


def block(m, q):
    words = np.array(sorted(sum(1 << i for i in s) for s in combinations(range(m), q)),
                     dtype=np.int64)
    occ = np.array([(words >> j) & 1 for j in range(m)])
    entries, rows, cols = [], [], []
    diag = np.full(len(words), 14*MU//6, dtype=np.int64)
    for weight, face in geometry(m):
        n = sum(occ[i] for i in face)
        # At each reset parallel face subtract f J*J/2, keeping the density pair.
        cut = DISCOUNT if weight == 9600 else 0
        diag += (UNIT//2)*n*n - ((MU+cut)//2)*n
        # In B only, reduce the deeper J*J coefficient to 3/8.
        if weight == 4500:
            diag -= ((UNIT-weight)//2)*n
            cut = UNIT-weight
        for i, j in combinations(face, 2):
            r = np.flatnonzero(occ[i] ^ occ[j])
            c = np.searchsorted(words, words[r] ^ ((1 << i) + (1 << j)))
            rows.extend(r)
            cols.extend(c)
            entries.extend([(UNIT-cut)//2]*len(r))
    if m == 22:
        diag += ((UNIT-MU)//2)*sum(occ[18:])
    H = coo_matrix((np.array(entries, dtype=np.int64), (rows, cols)),
                   shape=(len(words), len(words))).tocsr() + diags(diag, dtype=np.int64)
    return H, words


def propose(A, d, target):
    a = target/UNIT + .00012
    r = diags(1/np.sqrt(d))
    T = r @ A @ r / UNIT
    if len(d) < 45:
        e, v = np.linalg.eigh(T.toarray())
    else:
        e, v = eigsh(T, k=16, which="SA", tol=1e-11,
                     v0=np.random.default_rng(127).standard_normal(len(d)))
    keep = e < a
    Y = (r @ v[:, keep])*np.sqrt(a-e[keep])[None, :]
    assert Y.shape[1] <= 16 and np.max(abs(Y), initial=0) < .6
    return np.rint(Y*SCALE).astype(np.int64)


def patch(binary):
    columns = {}
    tests = [(22, range(1, 5))]
    if DISCOUNT == 5040:
        tests.insert(0, (18, range(3, 6)))
    for m, counts in tests:
        for q in counts:
            H, words = block(m, q)
            sizes = []
            modes = []
            target = floor(q) if m == 22 else AUX[q]
            for U in symmetry(words, m):
                d = np.array(U.power(2).sum(axis=0)).ravel()
                assert 1 <= d.min() and d.max() <= 4
                A = U.T @ H @ U
                assert A.dtype == np.int64
                sizes.append(len(d))
                B = A.toarray()
                B.flat[::len(d)+1] -= target*d
                assert np.max(abs(B)) < 600_000
                B *= DEN//UNIT
                if m == 22:
                    Y = propose(A, d, target)
                    Yd = d[:, None]*Y
                    B += 3*(Yd @ Yd.T)
                    modes.extend((U @ Y).T)
                local_positive(binary, B)
            if modes:
                Y = np.column_stack(modes)
                assert all(sum(int(a)**2 for a in col) < SCALE**2 for col in modes)
                for s in (0, 1):
                    columns[q,s] = Y[((words >> 16) & 1) == s]
            print("PASS patch", m, "count", q, "orders", *sizes, "columns", len(modes), flush=True)
    return columns


def compress(F):
    # Bound each private-spin Gram matrix by a slightly larger square factor.
    X = {}
    for l in range(5):
        keys = [(l+s, s) for s in (0, 1) if (l+s, s) in F]
        if not keys:
            continue
        V = np.column_stack([F[k] for k in keys])
        G = V.T @ V
        n = len(G)
        B = cholesky(G.astype(float)/SCALE**2 + np.eye(n)*1e-7)
        Z = np.rint(RES*B).astype(np.int64)
        assert abs(Z.astype(object)).max() < RES
        R = Z.T.astype(object) @ Z - G.astype(object)*(RES//SCALE)**2
        assert (2*R.diagonal() > abs(R).sum(axis=1)).all()
        for k in keys:
            d = F[k].shape[1]
            X[k] = Z[:, :d]
            Z = Z[:, d:]
    return X


def positive(binary, B):
    # B is a symmetric floor approximation at the standard local scale DEN.
    assert B.dtype == object and (B == B.T).all() and len(B) <= 2600
    B.flat[::len(B)+1] -= 2*len(B)
    assert abs(B).max() < 2**47
    local_positive(binary, B.astype(np.int64))


def joint(binary, F):
    X = compress(F)
    counts = sorted(q for q, s in F if s == 0)
    assert counts == [2, 3, 4]
    ranks = {q-s: len(A) for (q, s), A in X.items()}
    assert all(len(A) == ranks[q-s] for (q, s), A in X.items())
    grams = {k: (A.T @ A).astype(object) for k, A in F.items()}

    # The columns in any occupation have Gram bounded by (floor + .02) I.
    for q in counts:
        R = (floor(q)+240)*SCALE**2*np.eye(len(grams[q,0]), dtype=np.int64).astype(object)
        R -= UNIT*(grams[q,0]+grams[q,1])
        assert (2*R.diagonal() > abs(R).sum(axis=1)).all()
    print("PASS individual endpoints above -0.02")

    def diagonal(q, l):
        # Elementwise floor of I - D in units of DEN.
        ds = [floor(q)+floor(l+s)-2*GAIN for s in (0, 1)]
        assert min(ds) > 0
        A = (ds[1]*grams[q,0] + ds[0]*grams[q,1])*(-3*UNIT)
        return A//(ds[0]*ds[1]) + DEN*np.eye(len(A), dtype=np.int64).astype(object)

    for q in counts:
        for l in range(6):
            positive(binary, diagonal(q, l))
    print("PASS diagonal blocks, including all private complements")
    for n in range(3, 9):
        qs = [q for q in counts if n-q in ranks]
        widths = [F[q,0].shape[1]*ranks[n-q] for q in qs]
        size = sum(widths)
        assert size <= 2600
        ids = np.cumsum([0]+widths)
        D = np.zeros((size,size), dtype=object)
        C = np.zeros_like(D)
        for i,q in enumerate(qs):
            l = n-q
            u,z = ids[i:i+2]
            D[u:z,u:z] = np.kron(diagonal(q, l), np.eye(ranks[l], dtype=np.int64))
            for j,p in enumerate(qs):
                s = q+p-n
                if s not in (0, 1):
                    continue
                v,w = ids[j:j+2]
                d = floor(q)+floor(p)-2*GAIN
                # Row (i,y), column (j,x) receives X_q(x,i) X_p(y,j).
                B = X[q,s].T.astype(object)[:,None,None,:]*X[p,s][None,:,:,None]
                C[u:z,v:w] = ((3*UNIT)*B//(d*(RES//SCALE)**2)).reshape(z-u,w-v)
        for sign in (-1, 1):
            positive(binary, D+sign*C)
        print("PASS two signs, joint occupation", n, "order", size, flush=True)


if __name__ == '__main__':
    for DISCOUNT, GAIN in [(5040,12), (3600,66)]:
        print("Discount and gain in units of 1/12000", DISCOUNT, GAIN, flush=True)
        joint(sys.argv[1], patch(sys.argv[1]))
