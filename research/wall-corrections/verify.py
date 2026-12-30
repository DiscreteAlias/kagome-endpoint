"""Exact pair and endpoint checks at full hopping with a reflected correction."""
from pathlib import Path
import sys

import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.linalg import cholesky
from scipy.sparse.linalg import eigsh

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'full-walls'))
import full
from full import UNIT, DEN, SCALE, RES, positive, local_positive
from proof import symmetry

if not __debug__:
    raise RuntimeError("Enable assertions")
assert (UNIT, DEN, SCALE, RES) == (12000, 3*10**12, 10**6, 10**9)
case = int(sys.argv[2])
assert case in (21, 23)
full.MU = 12*case
full.DEEP = 5870 if case == 21 else 5858
assert full.DEEP % 2 == 0 and 2*full.DEEP*(UNIT-full.MU) <= UNIT*(UNIT-2*full.MU)
GAIN = 8 if case == 21 else 3
COUNTS = (2, 3, 4)


def floor(q):
    if case == 21:
        return [588, 336, 168, 552, 1140, 672][min(q, 5)]
    return [644, 368, 132, 600, 1152, 696][min(q, 5)]


def extension(binary, words, V):
    # Columns b_j^* V in the five-particle sector, where V lives at count four.
    row, site = np.nonzero(((words[:, None] >> np.arange(22)) & 1) == 0)
    out, indices = np.unique(words[row] | (1 << site), return_inverse=True)
    assert len(out) == 26334
    m = V.shape[1]
    columns = m*site[:, None] + np.arange(m)
    W = coo_matrix((V[row].ravel(), (np.repeat(indices, m), columns.ravel())),
                   shape=(len(out), 22*m)).tocsr()
    G = (W.T @ W).toarray()
    assert G.dtype == np.int64
    # Bound by 0.18, then use the removal identity.
    local_positive(binary, (18*DEN//100)*np.eye(len(G), dtype=np.int64) - 3*G)
    assert 5*floor(4)-floor(0)-18*UNIT//100 >= 4*floor(5) >= 4*floor(0)
    print('PASS count-five removal Gram, order', len(G), flush=True)


def modes(A, w, q):
    # Propose local factors in the four reflection sectors.
    sectors = []
    for U in symmetry(w, 22):
        d = np.asarray(U.power(2).sum(axis=0)).ravel()
        assert 1 <= min(d) and max(d) <= 4
        T = U.T @ A @ U
        r = diags(1/np.sqrt(d))
        H = r @ T @ r / UNIT
        if len(d) < 100:
            e, V = np.linalg.eigh(H.toarray())
        else:
            e, V = eigsh(H, k=16, which='SA', tol=1e-11,
                         v0=np.random.default_rng(111).normal(size=len(d)))
        cutoff = floor(q)/UNIT + .00011
        keep = e < cutoff
        Y = (r @ V[:, keep])*np.sqrt(cutoff-e[keep])[None, :]
        sectors.append((U, d, T, Y))
    assert len(sectors) == 4
    return sectors


def mix(sectors, mask, q):
    # Keep the two side parities disjoint. Only the odd side parity at q=3
    # has a coupling between the opposite end parities.
    widths = [Y.shape[1] for U, d, T, Y in sectors]
    assert max(widths) <= 16 and sum(widths) <= 32
    boundaries = np.cumsum([0]+widths)
    L = np.eye(sum(widths))
    if q == 3:
        assert widths[2:] == [5, 4]
        A, B = [(U @ Y)[mask == 0] for U, d, T, Y in sectors[2:]]
        P = np.sign(A.T @ B)
        S = np.zeros((5, 4))
        if case == 21:
            S[0] = -P[0] * [.013, .09, .056, .077]
            S[1:, 1] = P[1:, 1] * [-.017, -.046, .005, .052]
        else:
            S[0] = -P[0] * [.013, .09, .049, .057]
            S[1:, 1] = P[1:, 1] * [-.016, -.041, .007, .05]
        i, j, k = boundaries[2:]
        L[i:j, j:k], L[j:k, i:j] = S, S.T
        L = cholesky(L, lower=True)
    result = []
    for i, (U, d, T, Y) in enumerate(sectors):
        start, end = boundaries[i:i+2]
        Z = np.rint((Y @ L[start:end])*SCALE).astype(np.int64)
        assert np.max(abs(Z.astype(object))) <= 600000
        result.append(Z)
    for Z in result[:2]:
        for W in result[2:]:
            assert not np.any(Z.any(axis=0) & W.any(axis=0))
    return result


def patch(binary):
    F = {}
    for q in COUNTS:
        A, words = full.block(q)
        sectors = modes(A, words, q)
        mask = sum(((words >> j) & 1) << i for i, j in enumerate((16,18,20)))
        factors = mix(sectors, mask, q)
        Y = np.zeros((len(words), factors[0].shape[1]), dtype=np.int64)
        for (U, d, T, _), Z in zip(sectors, factors):
            Y += U @ Z
            B = T.toarray()
            B.flat[::len(B)+1] -= floor(q)*d
            assert abs(B).max() < 600000
            B *= DEN//UNIT
            X = d[:, None]*Z
            B += 3*(X @ X.T)
            local_positive(binary, B)
        assert all(sum(int(v)**2 for v in col) < SCALE**2 for col in Y.T)
        if q == 4:
            # No correction in this sector. Verify end parity per column.
            assert not np.any((factors[0].any(0) | factors[2].any(0)) &
                              (factors[1].any(0) | factors[3].any(0)))
            extension(binary, words, Y)
        for s in range(8):
            if s.bit_count() <= q:
                F[q,s] = Y[mask == s]
        print('PASS reflected average at count', q, 'columns', Y.shape[1], flush=True)
    return F


def compress(F):
    X = {}
    for l in range(5):
        keys = [(q,s) for q,s in F if q-s.bit_count() == l]
        V = np.column_stack([F[k] for k in keys])
        if V.shape[0] <= V.shape[1]:
            Z = V*(RES//SCALE)
        else:
            G = V.T @ V
            B = cholesky(G.astype(float)/SCALE**2 + np.eye(len(G))*1e-7)
            Z = np.rint(RES*B).astype(np.int64)
            assert abs(Z.astype(object)).max() < RES
            R = Z.T.astype(object) @ Z - G.astype(object)*(RES//SCALE)**2
            assert (2*R.diagonal() > abs(R).sum(axis=1)).all()
        for key in keys:
            d = F[key].shape[1]
            X[key] = Z[:, :d]
            Z = Z[:, d:]
    return X


def pair(binary, F):
    X = compress(F)
    ranks = [len(X[k]) for k in ((2,3), (2,1), (2,0), (3,0), (4,0))]
    assert all(len(a) == ranks[q-s.bit_count()] for (q,s),a in X.items())
    grams = {key: (A.T @ A).astype(object) for key,A in F.items()}
    blocks = {}
    for q in COUNTS:
        I = np.eye(F[q,0].shape[1], dtype=object)
        B = (floor(q)+180)*(DEN//UNIT)*I - 3*sum(A for (p,s),A in grams.items() if p == q)
        positive(binary, B)
        for l in range(6):
            # Floor each of at most eight signed summands before addition.
            T = DEN*I
            for (p,s), G in grams.items():
                if p == q:
                    denom = floor(q)+floor(l+s.bit_count())-2*GAIN
                    assert denom > 0
                    T = T+((-3*UNIT)*G)//denom
            T = T-8*len(T)*I
            blocks[q,l] = T
            positive(binary, T.copy())
    print('PASS oriented endpoints above -0.015 and all private complements', flush=True)
    for n in range(2,9):
        qs = [q for q in COUNTS if 0 <= n-q <= 4]
        widths = [F[q,0].shape[1]*ranks[n-q] for q in qs]
        size = sum(widths)
        assert size <= 2600
        ix = np.cumsum([0]+widths)
        D = np.zeros((size,size), dtype=object)
        C = np.zeros_like(D)
        for i,q in enumerate(qs):
            l = n-q
            u,z = ix[i:i+2]
            D[u:z,u:z] = np.kron(blocks[q,l], np.eye(ranks[l], dtype=np.int64))
            for j,p in enumerate(qs):
                v,w = ix[j:j+2]
                d = floor(q)+floor(p)-2*GAIN
                for s in range(8):
                    if s.bit_count() != q+p-n or (q,s) not in X or (p,s) not in X:
                        continue
                    T = X[q,s].T.astype(object)[:,None,None,:]*X[p,s][None,:,:,None]
                    C[u:z,v:w] += ((3*UNIT)*T//(d*(RES//SCALE)**2)).reshape(z-u,w-v)
        D.flat[::size+1] -= 3*size
        for sign in (-1,1):
            positive(binary, D+sign*C)
        print('PASS both signs at pair count', n, 'order', size, flush=True)


if __name__ == '__main__':
    assert 14*full.MU//6 == floor(0) and floor(1) == floor(0)-full.MU
    assert min(floor(i) for i in range(6)) > GAIN
    print('Shift in thousandths', case, flush=True)
    pair(sys.argv[1], patch(sys.argv[1]))
