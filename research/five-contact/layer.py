"""Exact local Gram checks for the diagonal block at five marked centers."""
from functools import lru_cache
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import block_diag, eigvalsh
from scipy.sparse import csr_matrix

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base.parent / "open-crossings"))
from stars import shapes, D, sub, modes, lower
from continuum import gram
from direct import form

UNIT = 10**6

def supports():
    def connected(T):
        reached = set(T[:1])
        while True:
            nxt = reached | {p for p in T if any(sub(p, q) in D for q in reached)}
            if nxt == reached:
                return len(reached) == len(T)
            reached = nxt

    # Restore all orientations and each possible placement in columns 0,1,2.
    blocks = [set() for i in range(6)]
    for T in shapes(5):
        if not connected(T):
            continue
        for j in range(6):
            for S in (T, [(y, x) for x, y in T]):
                a = min(x for x, y in S)
                b = min(y for x, y in S)
                for d in range(3 - max(x for x, y in S) + a):
                    blocks[len(T)].add(tuple(sorted((x-a+d, y-b) for x, y in S)))
            T = [(-y, x+y) for x, y in T]
    parts = sorted([(len(t), t) for group in blocks for t in group], reverse=True)

    @lru_cache(None)
    def multisets(n, start):
        if not n:
            return ((),)
        return tuple(T + tuple((x, y+11) for x, y in U)
                     for i in range(start, len(parts))
                     for m, T in parts[i:i+1] if m <= n
                     for U in multisets(n-m, i))

    return [u for u in multisets(5, 0) if min(x for x, y in u) == 0]


def rotate(f, d, h):
    return sum(1 << ((h+d*i) % 6) for i in range(6) if f >> i & 1)


def faces(T, opening):
    marks = []
    for x, y in T:
        f = sum(1 << D.index(sub(j, (x, y))) for j in T if sub(j, (x, y)) in D)
        if opening and any(abs(i-x) == 2 for i, j in T):
            if x:
                assert x == 2
                f = rotate(f, 1, 3)
            marks.append((True, min(f, rotate(f, -1, 5))))
        else:
            marks.append((False, min(rotate(f, d, h) for d in (1, -1) for h in range(6))))
    return tuple(sorted(marks))


def blocks(f, n, alpha, chi):
    W, J, labels = [], [], []
    for b in range(64):
        z = n - b.bit_count()
        if b & ~f or not 0 <= z <= 6:
            continue
        U = modes(z, bool(b))
        W.append(U)
        O = np.zeros((U.shape[1],)*2, dtype=np.int64)
        if z and chi:
            for h in (2, 3):
                L = lower(z, h) @ U
                O += L.T @ L
        J.append(O)
        for j in range(U.shape[1]):
            leaf = int(b.bit_count() == z == 1 and j == 0)
            labels.append((b, leaf))
    if not W:
        return
    Q = csr_matrix(block_diag(*W))
    d = (Q.T @ Q).diagonal()
    assert (Q.T @ Q).nnz == len(d) and d.min() > 0
    H = (Q.T @ csr_matrix(form(f, n)[0]) @ Q).toarray()
    B = UNIT*H - 2*chi*block_diag(*J)
    B -= np.diag(d * [alpha*(2*n-2-b.bit_count()) - 800000*leaf
                      for b, leaf in labels])
    for ell in range(64):
        if ell & ~f or ell.bit_count() > n:
            continue
        ix = [i for i, (b, _) in enumerate(labels) if b & ell == ell]
        if ix:
            yield (ell.bit_count(), B[np.ix_(ix, ix)] - 800000*ell.bit_count()*np.diag(d[ix]), d[ix])


# Extra gain for exactly one forced leaf, indexed by the size of f.
# Applied at the three-column opening only.
BONUS = {
    4: (1870000, 960000, 530000, 380000),
    5: (4300000, 2900000, 1900000, 1300000),
    6: (7500000, 5700000, 4200000, 3500000),
}


def certify(outside, f, alpha):
    # Propose a common scalar using floats. Prove it on each block by integer arithmetic.
    data = []
    for n in range(8):
        for k, B, d in blocks(f, n, alpha, 289000*outside):
            gain = k*(52000 if alpha == 200000 else 57000)
            if k == 1 and n in BONUS and alpha == 140000:
                gain = BONUS[n][f.bit_count()-1]
            data.append((B - np.diag(2*gain*d), d))
    low = min(eigvalsh(B/np.sqrt(np.outer(d, d)), subset_by_index=[0, 0])[0]
              for B, d in data)
    price = int(np.floor(low/2)) - 150
    assert abs(price) < 8*UNIT
    for B, d in data:
        gram(B - np.diag(2*price*d))
    return price, len(data)


def run(opening, alpha, target):
    sets = supports() if opening else [T for T in shapes(5) if len(T) == 5]
    rows = set(faces(T, opening) for T in sets)
    prices = {k: certify(*k, alpha) for k in sorted(set().union(*rows))}
    floor = 2*alpha + min(sum(prices[k][0] for k in row) for row in rows)
    print(len(sets), "supports,", len(rows), "neighborhood multisets,", len(prices),
          "prices,", sum(v[1] for v in prices.values()), "Gram checks,", floor, "/ 10^6")
    assert floor >= target


if __name__ == "__main__":
    run(False, 200000, 409000)
    run(True, 140000, 297000)
