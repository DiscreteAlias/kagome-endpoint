"""A local inequality on the six triangles of a hexagon."""
from itertools import combinations, combinations_with_replacement
import numpy as np
from scipy.sparse import coo_matrix


def move(mask, p):
    return sum(1 << j for i, j in enumerate(p) if mask >> i & 1)


def basis():
    # Odd under interchange of centers, even under reflection about their line.
    swap = [0, 2, 1, 4, 3]
    mirror = [0, 3, 4, 1, 2]
    seen = set()
    result = []
    for a, b in combinations_with_replacement(range(32), 2):
        if a.bit_count() != b.bit_count() or (a, b) in seen:
            continue
        pos = {(a, b), (move(a, mirror), move(b, mirror))}
        pos |= {(y, x) for x, y in pos}
        neg = {(move(x, swap), move(y, swap)) for x, y in pos}
        seen |= pos | neg
        if not pos & neg:
            result.append({**dict.fromkeys(pos, 1), **dict.fromkeys(neg, -1)})
    return result


def block(n, terms):
    # Columns are vec(2H), vec(2Q) and the six translates of each price summed.
    masks = [x for x in range(4096) if x.bit_count() == n]
    loc = {v: i for i, v in enumerate(masks)}
    width = len(masks)
    rules = [[] for _ in range(32)]
    for index, ps in enumerate(terms, 2):
        for (a, b), z in ps.items():
            rules[a].append((b, index, z))
    rows, cols, vals = [], [], []
    for i, x in enumerate(masks):
        def add(y, k, z):
            rows.append(i * width + loc[y])
            cols.append(k)
            vals.append(z)
        add(x, 1, 2 * n - 2 - (x >> 6).bit_count())
        for j in range(6):
            m, p = (j - 1) % 6, (j + 1) % 6
            face = [1 << j, 1 << p, 64 << j]
            add(x, 0, (x & sum(face)).bit_count() ** 2)
            for s, t in combinations(face, 2):
                if bool(x & s) != bool(x & t):
                    add(x ^ s ^ t, 0, 1)
            sites = [j, m, m + 6, p, j + 6]
            raw = sum(((x >> h) & 1) << u for u, h in enumerate(sites))
            for end, k, z in rules[raw]:
                add(x ^ move(raw ^ end, sites), k, z)
    V = coo_matrix((np.array(vals, dtype=np.int64), (rows, cols)),
                   shape=(width * width, 2 + len(terms))).tocsr()
    return masks, V

from scipy.linalg import cholesky, eigh
from scipy.sparse import csr_matrix

if not __debug__:
    raise RuntimeError('Use Python assertions')

scale = 10**6
D = scale**2
tau = 2849386
u = 126405
h = 980000
lam = 880000
prices = [158577, 258858, -204478, 650000, -519199, -635881, -192746,
          -101917, 488634, 273094, -558123, -278471, 323738, 157289,
          -57603, 254380, -650000, 650000, 347133, -650000, 650000,
          -650000, -650000, 52119, 650000, -334440, 650000, -650000,
          650000, 363729]


def positive(B):
    # B is an integer numerator over D. Floating point only proposes G.
    n = len(B)
    assert 1 <= n <= 4000 and B.dtype == np.int64
    assert np.array_equal(B, B.T) and -(2**48) < B.min() <= B.max() < 2**48
    F = cholesky(B / D - .0001 * np.eye(n), lower=True)
    X = np.rint(F * (64 * scale))
    assert (abs(X) < 2**31).all()
    G = X.astype(np.int64)
    assert all(sum(v*v for v in row) < 2**61 for row in G.tolist())
    # Cauchy bounds every partial dot product. Scaling B uses < 2**60.
    P = csr_matrix(G)
    R = (B << 12) - (P @ P.T).toarray()
    assert -(2**50) < R.min() <= R.max() < 2**50
    assert (2 * R.diagonal() > abs(R).sum(axis=1)).all()


def extract(mask, sites):
    return sum(((mask >> s) & 1) << i for i, s in enumerate(sites))


def factors():
    terms = basis()
    assert len(terms) == len(prices) == 30
    assert (D + tau * u) % 2 == 0
    w = np.array([tau * scale // 2, -(D + tau * u) // 2] +
                 [v * scale for v in prices], dtype=np.int64)
    assert max(abs(int(v)) for v in w) < 2 * D
    shared = [0, 5, 11, 1, 6]
    rest = [s for s in range(12) if s not in shared]
    data = []
    for n in range(13):
        masks, V = block(n, terms)
        size = len(masks)
        assert abs(V).sum(axis=1).max() < 200
        B = (V @ w).reshape(size, size)
        B.flat[::size+1] += (h - lam) * scale
        assert np.array_equal(B, B.T)
        # Seek a low rank integer correction. Check it against the full block.
        e, P = eigh(B / D, subset_by_value=(-np.inf, .001))
        Y = np.rint(P * np.sqrt(.001 - e) * scale)
        assert Y.shape[1] <= 80 and (abs(Y) < 2 * scale).all()
        Y = Y.astype(np.int64)
        positive(B + Y @ Y.T)
        for y in Y.T:
            a = np.zeros((128, 32), dtype=np.int64)
            for mask, val in zip(masks, y):
                a[extract(mask, rest), extract(mask, shared)] = val
            assert y @ y == (a*a).sum()
            data.append((n, a))
    print("PASS 12 sites, all occupation sectors, factor columns", len(data))
    return data


def joint(data):
    charges = np.array([n for n, _ in data])
    left = np.stack([a for _, a in data])
    right = left[:, :, [move(x, [0, 2, 1, 4, 3]) for x in range(32)]]
    spins = np.array([v.bit_count() for v in range(128)])
    # All dot products here use at most 4096 products of size < 4 * D.
    local = left.reshape(len(data), -1)
    gram = local @ local.T
    for t in range(20):
        i, v = np.where(charges[:, None] + spins[None, :] == t)
        if not len(i):
            continue
        diag = gram[np.ix_(i, i)] * (v[:, None] == v[None, :])
        cross = np.zeros_like(diag)
        for j, (mode, spectator) in enumerate(zip(i, v)):
            cross[j] = (left[mode, v] * right[i, spectator]).sum(axis=1)
        assert np.array_equal(cross, cross.T)
        for sign in [-1, 1]:
            B = sign * cross - diag
            B.flat[::len(i)+1] += 2 * lam * scale
            positive(B)
        print("PASS 19 sites, occupation", t, "both signs, order", len(i))
    print("PASS jump <= 49/225 < 2/9")


if __name__ == "__main__":
    joint(factors())
