"""Enumerate charge-two stars with persistent neighbor occupation labels."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys

import numpy as np

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base.parent / "matched-cutoffs" / "five"))
from frag5 import shapes, D, sub, modes, masks, star


@lru_cache(None)
def canon(F, G, b):
    def rotate(n, d, h):
        return sum(1 << ((h+i*d) % 6) for i in range(6) if n >> i & 1)
    return min((rotate(F, d, h), rotate(G, d, h), rotate(b, d, h))
               for d in [1, -1] for h in range(6))


def slot(n, k, F, G, b, p):
    a, g, d = canon(F, G, b)
    return n, k, a, g, d, p


def enumeration(leaves=None):
    rows = set()
    for T in shapes(4):
        m = len(T)
        side = [[1 << D.index(sub(v, u)) if sub(v, u) in D else 0
                 for v in T] for u in T]
        edges = [(i, j) for i, j in combinations(range(m), 2) if side[i][j]]
        for z in range(1 << len(edges)):
            c = [0]*m
            for h, (i, j) in enumerate(edges):
                if z >> h & 1:
                    c[i] |= side[i][j]
                    c[j] |= side[j][i]
            for r in product(range(7), repeat=m):
                if sum(r) + z.bit_count() != m + 2:
                    continue
                occ = [a+b.bit_count() for a, b in zip(r, c)]
                # The alternating mode (p=0) needs an incident bridge.
                options = [[0, 1] if a == 1 and b else [1] for a, b in zip(r, c)]
                for p in product(*options):
                    row = []
                    for i in range(m):
                        F = G = 0
                        k = m-1
                        for j, t in enumerate(side[i]):
                            if not t:
                                continue
                            if p[j] == 0 and c[j] == side[j][i]:
                                k -= 1
                                continue
                            F |= t
                            outside = occ[j] - int(bool(c[i] & t))
                            if occ[i] in (1, 2, 3) and outside >= 2:
                                G |= t
                        label = slot(occ[i], k, F, G, c[i], p[i])
                        if leaves is not None and m == 4 and p[i]:
                            # Reference leaves outside the actor, before opening.
                            count = sum(j != i and p[j] == 0 and c[j].bit_count() == 1
                                        for j in range(m))
                            leaves[label] = max(leaves.get(label, 0), count)
                        row.append(label)
                    rows.add(tuple(sorted(row)))
    S = sorted({s for row in rows for s in row})
    ix = {s: j for j, s in enumerate(S)}
    R = sorted(set(s[:4] for s in S))
    return R, S, ix, sorted(tuple(ix[s] for s in row) for row in rows)


class Index:
    # Discard the original prices. The Hamiltonian itself is independent of G.
    def __getitem__(self, a):
        return 0


@lru_cache(None)
def get(n, k, F):
    return star((n, k, F), Index())


def block(root, ix):
    n, k, F, G = root
    H, d, _ = get(n, k, F)
    indices = []
    for b in range(64):
        z = n - b.bit_count()
        if z < 0 or z > 6 or (b & ~F).bit_count()+k >= 4:
            continue
        for i in range(modes(z, b != 0).shape[1]):
            p = int(not (z == 1 and b and i == 0))
            indices.append(ix[slot(n, k, F, G, b, p)])
    assert len(indices) == len(d)
    return H, d, np.array(indices)
