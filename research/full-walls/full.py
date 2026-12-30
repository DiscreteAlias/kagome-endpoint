"""Positive slope for the full-hopping seven-column strip."""
from itertools import product, combinations
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import cholesky
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'parallel-walls'))
from parallel import UNIT, SCALE, DEN, RES, positive
from proof import local_positive

if not __debug__:
    raise RuntimeError('Enable Python assertions')

assert (UNIT, SCALE, DEN, RES) == (12000, 10**6, 3*10**12, 10**9)
MU = 126
GAIN = 6
DEEP = 5928
assert DEEP % 2 == 0 and 2*DEEP*(UNIT-MU) <= UNIT*(UNIT-2*MU)


def floor(q):
    return [294, 144, 360, 504, 336][min(q, 4)]


def block(q):
    words = np.array(sorted(sum(1 << i for i in s) for s in combinations(range(22), q)),
                     dtype=np.int64)
    occ = [(words >> i) & 1 for i in range(22)]
    faces = [(UNIT, (12+b, 14+b, 16+b)) for b in range(2)]
    for side, end in product(range(2), repeat=2):
        x, y, z, t = [6*side+(1-2*end)*j % 6 for j in range(4)]
        faces += [(UNIT, (x, y, 12+2*side+end)),
                  (UNIT, (y, z, 18+2*side+end)), (DEEP, (z, t))]
    rows, cols, vals = [], [], []
    diag = np.full(len(words), 14*MU//6, dtype=np.int64)
    for weight, face in faces:
        n = sum(occ[i] for i in face)
        diag += (UNIT//2)*n*(n-1) + ((weight-MU)//2)*n
        for i, j in combinations(face, 2):
            r = np.flatnonzero(occ[i] ^ occ[j])
            c = np.searchsorted(words, words[r] ^ ((1 << i) + (1 << j)))
            rows.extend(r)
            cols.extend(c)
            vals.extend([weight//2]*len(r))
    A = coo_matrix((vals, (rows, cols)), shape=(len(words),)*2).tocsr()
    return A+diags(diag, dtype=np.int64), words


def patch(binary):
    from proof import symmetry
    F = {}
    for q in (2, 3, 4):
        A, words = block(q)
        modes, orders = [], []
        for U in symmetry(words, 22):
            d = np.asarray(U.power(2).sum(axis=0)).ravel()
            assert 1 <= min(d) and max(d) <= 4
            T = U.T @ A @ U
            orders.append(len(d))
            B = T.toarray()
            B.flat[::len(B)+1] -= floor(q)*d
            assert abs(B).max() < 600000
            B *= DEN//UNIT
            if q != 4:
                r = diags(1/np.sqrt(d))
                H = r @ T @ r / UNIT
                if len(d) < 100:
                    e, V = np.linalg.eigh(H.toarray())
                else:
                    e, V = eigsh(H, k=16, which='SA', tol=1e-11,
                                 v0=np.random.default_rng(37).standard_normal(len(d)))
                cutoff = floor(q)/UNIT + .00015
                keep = e < cutoff
                Y = np.rint((r @ V[:, keep])*np.sqrt(cutoff-e[keep])[None, :]*SCALE)
                assert Y.shape[1] <= 16 and np.max(abs(Y), initial=0) <= 600000
                Y = Y.astype(np.int64)
                Z = d[:, None]*Y
                B += 3*(Z @ Z.T)
                modes.extend((U @ Y).T)
            local_positive(binary, B)
        if q != 4:
            assert all(sum(int(x)**2 for x in col) < SCALE**2 for col in modes)
            Y = np.column_stack(modes)
            mask = sum(((words >> j) & 1) << i for i,j in enumerate((16,18,20)))
            for s in range(8):
                if s.bit_count() <= q:
                    F[q,s] = Y[mask == s]
        print('PASS patch', q, 'orders', *orders, 'columns', len(modes), flush=True)
    return F


def compress(F):
    X = {}
    for l in range(4):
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
    ranks = [len(X[k]) for k in ((2,3), (2,1), (2,0), (3,0))]
    assert all(len(a) == ranks[q-s.bit_count()] for (q,s),a in X.items())
    grams = {key: (A.T @ A).astype(object) for key,A in F.items()}
    blocks = {}
    for q in (2,3):
        I = np.eye(F[q,0].shape[1], dtype=object)
        B = (floor(q)+60)*SCALE**2*I - UNIT*sum(A for (p,s),A in grams.items() if p == q)
        assert (2*B.diagonal() > abs(B).sum(axis=1)).all()
        for l in range(5):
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
    print('PASS individual patches above -0.005 and all private complements', flush=True)
    for n in range(2,7):
        qs = [q for q in (2,3) if 0 <= n-q <= 3]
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
    assert 14*MU//6 == floor(0) <= floor(4) and floor(1) <= floor(0)-MU
    pair(sys.argv[1], patch(sys.argv[1]))
