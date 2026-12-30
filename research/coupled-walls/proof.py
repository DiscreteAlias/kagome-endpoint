"""A two-patch lower bound for fully coherent boundary rings."""
from itertools import combinations, product
import subprocess
import sys

import numpy as np
from scipy.linalg import cholesky
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh


# All local energies are in 1/12,000.  F is rounded to millionths.
UNIT = 12_000
MU = 1518
CLIP = 1200
MARGIN = 15
SMALL = {3: -240, 4: 480, 5: 2220}
SCALE = 1_000_000
DEN = 3*SCALE**2


def geometry(m):
    # Rings at 6*s+j, original crossing spins at 12+2*s+b, central
    # spins at 16+b, deeper bridges (22-site patch) at 18+2*s+b.
    for s, b in product(range(2), repeat=2):
        x, y, z, t = [6*s+(1-2*b)*j % 6 for j in range(4)]
        yield UNIT, (x, y, 12+2*s+b)
        yield 9600, (y, z)
        if m == 22:
            yield UNIT, (z, t, 18+2*s+b)
        else:
            yield 4500, (z, t)
    for b in range(2):
        yield UNIT, (12+b, 14+b, 16+b)


def block(m, q):
    words = np.array(sorted(sum(1 << i for i in s) for s in combinations(range(m), q)),
                     dtype=np.int64)
    occ = np.array([(words >> j) & 1 for j in range(m)])
    entries, rows, cols = [], [], []
    diag = np.full(len(words), 14*MU//6, dtype=np.int64)
    for weight, face in geometry(m):
        n = sum(occ[i] for i in face)
        diag += (weight//2)*n*n - (MU//2)*n
        for i, j in combinations(face, 2):
            r = np.flatnonzero(occ[i] ^ occ[j])
            c = np.searchsorted(words, words[r] ^ ((1 << i) + (1 << j)))
            rows.extend(r)
            cols.extend(c)
            entries.extend([weight//2]*len(r))
    if m == 22:
        diag += ((UNIT-MU)//2)*sum(occ[18:])
    H = coo_matrix((np.array(entries, dtype=np.int64), (rows, cols)),
                   shape=(len(words), len(words))).tocsr() + diags(diag, dtype=np.int64)
    return H, words


def symmetry(words, m):
    # Permute the two sides and the two ends independently.
    def perm(i, a, b):
        if i < 12:
            s, j = divmod(i, 6)
            return 6*(s ^ a)+(1-2*b)*j % 6
        if 16 <= i < 18:
            return i ^ b
        offset = 12 if i < 16 else 18
        return offset + ((i-offset) ^ (2*a+b))

    orbits = {}
    group = list(product(range(2), repeat=2))
    for a, b in group:
        moved = sum(((words >> i) & 1) << perm(i, a, b) for i in range(m))
        orbits[a, b] = np.searchsorted(words, moved)
        assert np.array_equal(words[orbits[a, b]], moved)
    total = 0
    for r, t in group:
        rows, cols, signs = [], [], []
        n = 0
        for i in range(len(words)):
            js = [orbits[g][i] for g in group]
            if i != min(js):
                continue
            char = [(-1)**(a*r+b*t) for a, b in group]
            d = dict(zip(js, char))
            if any(d[j] != s for j, s in zip(js, char)):
                continue
            rows.extend(d)
            signs.extend(d.values())
            cols.extend([n]*len(d))
            n += 1
        total += n
        if n:
            yield coo_matrix((np.array(signs, dtype=np.int64), (rows, cols)),
                             shape=(len(words), n)).tocsr()
    assert total == len(words)


def local_positive(binary, B):
    # B/DEN, where (192,000,000)^2 / DEN = 12,288.
    assert B.dtype == np.int64 and len(B) <= 2600
    B = np.ascontiguousarray(B)
    T = B.astype(float)/DEN
    T.flat[::len(B)+1] -= 0.00004
    G = np.rint(192_000_000*cholesky(T, lower=True))
    assert np.max(abs(G)) < 2**31
    G = np.ascontiguousarray(G, dtype=np.int32)
    with subprocess.Popen([binary], stdin=subprocess.PIPE) as proc:
        proc.stdin.write(f"{len(B)}\n".encode("ascii"))
        for data in B, G:
            proc.stdin.write(memoryview(data).cast('B'))
        proc.stdin.close()
        if proc.wait():
            raise ArithmeticError("integer Gram check failed")


def propose(A, d):
    # A in the non-normalized orbit basis. The columns returned here
    # are coefficients in that basis, divided by SCALE in the proof.
    a = CLIP/UNIT + .00012
    r = diags(1/np.sqrt(d))
    T = r @ A @ r / UNIT
    if len(d) < 30:
        e, v = np.linalg.eigh(T.toarray())
    else:
        e, v = eigsh(T, k=8, which="SA", tol=1e-11,
                     v0=np.random.default_rng(451).standard_normal(len(d)))
    keep = e < a
    Y = (r @ v[:, keep])*np.sqrt(a-e[keep])[None, :]
    assert Y.shape[1] <= 8 and np.max(abs(Y), initial=0) < .5
    return np.rint(Y*SCALE).astype(np.int64)


def certify(binary):
    factors = []
    negative = False
    for m, counts in [(18, range(3, 6)), (22, range(1, 5))]:
        for q in counts:
            H, words = block(m, q)
            sizes = []
            for U in symmetry(words, m):
                d = np.array(U.power(2).sum(axis=0)).ravel()
                assert 1 <= d.min() and d.max() <= 4
                A = U.T @ H @ U
                assert A.dtype == np.int64
                sizes.append(len(d))
                target = CLIP if m == 22 else SMALL[q]
                B = A.toarray()
                B.flat[::len(d)+1] -= target*d
                assert np.max(abs(B)) < 600_000
                B *= DEN//UNIT
                if m == 22:
                    Y = propose(A, d)
                    Yd = d[:, None]*Y
                    B += 3*(Yd @ Yd.T)
                    for f in (U @ Y).T:
                        factors.append((words, f))
                        if q == 3:
                            # A single patch has Rayleigh quotient below -0.012.
                            cost = sum(int(a)*int(b) for a, b in zip(f, H @ f))
                            norm = sum(int(a)**2 for a in f)
                            negative |= cost < -144*norm
                local_positive(binary, B)
            print("PASS patch", m, "occupation", q, "orders", *sizes, flush=True)
    assert negative
    print("PASS one patch below -0.012 at occupancy 3")
    return factors


def small_positive(B):
    # Arbitrary-precision Python integer residual. Only the proposal
    # uses the floating approximation to this matrix.
    assert B.dtype == object and (B == B.T).all()
    S = 10**11
    T = B.astype(float)/float(SCALE**4)
    T.flat[::len(B)+1] -= 1e-9
    X = np.rint(S*cholesky(T, lower=True))
    G = np.array([[int(x) for x in row] for row in X], dtype=object)
    R = S**2*B - SCALE**4*(G @ G.T)
    assert (2*R.diagonal() > abs(R).sum(axis=1)).all()


def overlap(factors):
    # Split at central site 16. The reflection exchanges 16 and 17.
    r = len(factors)
    assert r == 8
    private = sorted(set(int(w) & ~(1 << 16) for words, _ in factors for w in words))
    Q = np.zeros((len(private), 2*r), dtype=np.int64)
    for i, (words, f) in enumerate(factors):
        rows = np.searchsorted(private, words & ~(1 << 16))
        cols = 2*i + ((words >> 16) & 1)
        Q[rows, cols] = f
        assert sum(int(x)**2 for x in f) < SCALE**2
    U = (Q.T @ Q).astype(object)
    I = np.eye(r, dtype=np.int64).astype(object)
    T = (2*(CLIP-MARGIN)*SCALE**2//UNIT)*I - U[::2, ::2] - U[1::2, 1::2]
    # Pad the private vectors with orthogonal components of norm .01.
    W = U + (SCALE**2//10_000)*np.eye(2*r, dtype=np.int64).astype(object)
    D = np.kron(T, W)
    L = np.kron(I, W)
    swap = np.arange(2*r*r).reshape(r, r, 2).transpose(1, 0, 2).ravel()
    C = L @ L[swap]
    for sign in (-1, 1):
        small_positive(D + sign*C)
        print("PASS overlap sign", sign, "rank", r, "order", len(D))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    overlap(certify(sys.argv[1]))
