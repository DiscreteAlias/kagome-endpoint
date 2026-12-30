"""Stars on the charge-two core of horizontal span at most two."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import block_diag

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base.parent / "four-contact"))
from spectators import shapes, D, sub, modes, masks, get, slot
from rings import lower


def supports():
    def connected(T):
        reached = set(T[:1])
        while True:
            nxt = reached | {p for p in T if any(sub(p, q) in D for q in reached)}
            if nxt == reached:
                return len(reached) == len(T)
            reached = nxt

    # Restore all orientations and each possible placement in columns 0,1,2.
    blocks = [set() for i in range(5)]
    for T in shapes(4):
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

    return [u for i in range(1, 5) for u in multisets(i, 0) if min(x for x, y in u) == 0]


@lru_cache(None)
def orient(side, crossed, n, k, F, G, b, p):
    if not side:
        return (0,) + slot(n, k, F, G, b, p)

    def rotate(m, h, d):
        return sum(1 << ((h+d*i) % 6) for i in range(6) if m >> i & 1)

    # Orient inward to the right, then identify the two vertical reflections.
    H = 3 if side < 0 else 0
    a, g, d = min((rotate(F, h, d), rotate(G, h, d), rotate(b, h, d))
                  for h, d in ((H, 1), (H+5, -1)))
    return 1+crossed, n, k, a, g, d, p


@lru_cache(None)
def occupations(m, z):
    return [r for r in product(range(7), repeat=m) if sum(r) + z == m + 2]


def enumeration():
    rows = set()
    patterns = supports()
    assert len(patterns) == 172
    for T in patterns:
        m = len(T)
        dirs = [[1 << D.index(sub(v, u)) if sub(v, u) in D else 0
                 for v in T] for u in T]
        edges = [(i, j) for i, j in combinations(range(m), 2) if dirs[i][j]]
        xs = [x for x, y in T]
        side = [1 if x+2 in xs else -1 if x-2 in xs else 0 for x in xs]
        for z in range(1 << len(edges)):
            c = [0]*m
            crossed = [0]*m
            for h, (i, j) in enumerate(edges):
                if z >> h & 1:
                    c[i] |= dirs[i][j]
                    c[j] |= dirs[j][i]
                    for w in range(m):
                        if side[w] and w not in (i, j):
                            if {xs[w], xs[w]+side[w]} == {xs[i], xs[j]}:
                                crossed[w] = 1
            for r in occupations(m, z.bit_count()):
                occ = [a+b.bit_count() for a, b in zip(r, c)]
                options = [[0, 1] if a == 1 and b else [1] for a, b in zip(r, c)]
                for p in product(*options):
                    row = []
                    for i in range(m):
                        F = G = 0
                        k = m-1
                        for j, t in enumerate(dirs[i]):
                            if not t:
                                continue
                            if p[j] == 0 and c[j] == dirs[j][i]:
                                k -= 1
                                continue
                            F |= t
                            if occ[i] in (1, 2, 3) and occ[j]-int(bool(c[i] & t)) >= 2:
                                G |= t
                        row.append(orient(side[i], crossed[i], occ[i], k, F, G, c[i], p[i]))
                    rows.add(tuple(sorted(row)))
    keys = sorted({s for row in rows for s in row})
    index = {s: i for i, s in enumerate(keys)}
    roots = sorted(set(s[:5] for s in keys))
    return roots, index, sorted(tuple(index[s] for s in row) for row in rows)


def matrices(root, index):
    v, n, k, F, G = root
    H, d, _ = get(n, k, F)
    keep = []
    ids = []
    out = []
    for b in range(64):
        z = n-b.bit_count()
        if not (0 <= z <= 6 and (b & ~F).bit_count()+k < 4):
            continue
        W = modes(z, b != 0)
        use = not v or not b & 12
        if use:
            O = np.zeros((W.shape[1],)*2, dtype=np.int64)
            if v and z and (b & 33 or v == 2):
                for h in (2, 3):
                    J = lower(z, h) @ W
                    O += J.T @ J
            out.append(O)
        for j in range(W.shape[1]):
            keep.append(use)
            if use:
                s = orient(int(bool(v)), int(v == 2), n, k, F, G, b,
                           int(not (z == 1 and b and j == 0)))
                ids.append(index[s])
    assert len(keep) == len(d)
    return H[np.ix_(keep, keep)], d[keep], np.array(ids), block_diag(*out)
