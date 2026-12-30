"""Keep the full product return using the residual star matrices at five marks."""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import block_diag
from scipy.sparse import csr_matrix

if not __debug__:
    raise RuntimeError("Enable assertions")

base = Path(__file__).resolve().parent
sys.path[:0] = [str(base.parent/k) for k in ("open-crossings", "five-contact")]
from verify import seam, four
from rings import masks
from layer import UNIT, BONUS, modes, lower, rotate, certify, supports, faces, form, gram


def sources():
    data = defaultdict(list)
    lines = (base/"ports.dat").read_text().splitlines()
    assert len(lines) == 1207
    for line in lines:
        n, k, f, g, mass, *a = map(int, line.split())
        assert mass > 0 and not len(a) % 3 and not g & ~f and not f & ~18
        assert 1 <= n <= 5 and 0 <= k <= 3 and f.bit_count() <= k
        assert len(set(a[::3])) == len(a)//3
        assert all(0 <= i < 64*64 and not (i//64) & ~18 for i in a[::3])
        data[n, k, f].append((mass, a))
    return data


def prices():
    rows = set(faces(t, True) for t in supports())
    table = {k: certify(*k, 140000) for k in sorted(set().union(*rows))}
    floor = 280000 + min(sum(table[k][0] for k in row) for row in rows)
    assert floor >= 297000
    print("PASS five-mark diagonal after gains and openings", floor, "/ 1e6")
    return {f: p for (side, f), (p, _) in table.items() if side}


@lru_cache(None)
def block(n, f, ell, price):
    # Extreme actor, horizontal span two, no seam outside this star.
    assert not f & 12 and f.bit_count() <= 4 and not ell & ~f and not ell & ~18
    roots, out, keys, charges = [], [], [], []
    l = ell.bit_count()
    bonus = 57000*l
    if l == 1 and n in BONUS:
        bonus = BONUS[n][f.bit_count()-1]
    for b in range(64):
        z = n-b.bit_count()
        if b & ~f or not 0 <= z <= 6:
            continue
        U = modes(z, bool(b))
        roots.append(U)
        O = np.zeros((U.shape[1],)*2, dtype=np.int64)
        if b & 33 and z:
            for h in (2, 3):
                J = lower(z, h) @ U
                O += J.T @ J
        out.append(O)
        if z == 1:
            labels = ([0] if b else [])+[2, 4, 8, 16, 32]
        elif z == 0:
            labels = [1]
        else:
            labels = masks[z]
        assert len(labels) == U.shape[1]
        for lab in labels:
            leaf = int(lab == 0 and b.bit_count() == 1)
            keys.append(64*b+lab)
            charges.append(140000*(2*n-2-b.bit_count()) - 800000*(leaf-l)
                           + 2*(price+bonus))
    U = csr_matrix(block_diag(*roots))
    d = (U.T @ U).diagonal()
    H = (U.T @ csr_matrix(form(f, n)[0]) @ U).toarray()
    B = UNIT*H - 578000*block_diag(*out) - np.diag(d*charges)
    keep = [i for i, key in enumerate(keys) if key//64 & ell == ell]
    B = B[np.ix_(keep, keep)]
    look = {keys[i]: j for j, i in enumerate(keep)}
    assert len(look) == len(B)
    gram(B - np.diag(d[keep]))
    return B, look


def test_response(table):
    data = sources()
    d = four.norms()
    den = sum(d.values())
    cost = 0
    for r, value in [(1, 1), (2, 68), (3, 12069), (4, 53267)]:
        for h in (0, 1, 32, 33):
            if h.bit_count() >= r:
                continue
            Z = np.zeros((2, 2), dtype=object)
            for (n, k, f0), L in data.items():
                for ell in (0, 2, 16, 18):
                    if ell & f0 or ell.bit_count() != 4-r-k or ell.bit_count() > n:
                        continue
                    f = f0 | ell | h
                    B, look = block(n, f, ell, table[min(f, rotate(f, -1, 5))])
                    Z += four.response(B, look, L)
            A = 2*den*value*np.eye(2, dtype=object) - UNIT**2*Z
            assert A[0, 0] > 0 and A[0, 1] == A[1, 0]
            assert A[0, 0]*A[1, 1] > A[0, 1]**2
        print("PASS spectator", r, "response <", value, "/ 1e6")
        cost += Q(4*d[r]*value, den*UNIT)
    assert cost < Q(".024704")
    print("PASS five-mark product debit < 0.024704")
    print("PASS", block.cache_info().currsize, "no-external-seam blocks")


def load_outer():
    header, path, *lines = (base/"outer.dat").read_text().splitlines()
    assert header == seam.rows and path.startswith("path ")
    stats = {}
    for line in lines:
        mass, typ, m, s, b = map(int, line.split())
        assert typ in (0, 1) and 1 <= m <= 7 and (typ, m) not in stats
        assert mass > 0 and s >= b >= 0
        stats[typ, m] = tuple(a*seam.v[m]**2 for a in (mass, s, b))
    for m in range(1, 8):
        d, s, b = (sum(row[j] for (t, i), row in stats.items() if i == m)
                   for j in range(3))
        assert d == sum(z for (w, i), z in seam.D.items() if w <= 1 and i == m)
        assert (s, b) == seam.S.get((1, m), (0, 0))
    return stats


def debit(stats, c):
    cost = Q(0)
    for (a, m), (_, s, b) in stats.items():
        for (t, n), (d, _, _) in stats.items():
            u = c + Q(".16")*(a+t)
            cost += (s-b/(2-u))*d/(1-u)
    return cost/(2*seam.norm(1)**2)


def compare():
    seam.load()
    stats = load_outer()
    t = seam.kernel(4)
    for q, c in [(Q(".00015"), Q(".2522")), (Q(".195"), Q(".27134"))]:
        assert sum(t.values())+q*seam.penalty({p: -z for p, z in t.items()}, q) < c
        for r in range(4, 11):
            assert seam.surplus(r, q) >= seam.debit(r, c)
        cost = debit(stats, c)
        v = seam.surplus(3, q) - cost - Q(".294801") - Q(".024704")
        print("PASS q <=", q, "crossing debit <",
              int(cost*10**6)+1, "/ 1e6, surplus >", int(v*10**6), "/ 1e6")
        assert v > (Q(".013314") if q < Q(".001") else Q(".001844"))
    assert Q(".0293")**2 < (Q(".2714")-Q(".2522"))*(Q(".297")-Q(".2522"))
    assert Q(".044")**2 < (Q(".2714")-Q(".2522"))*(Q(".297")-Q(".2522")+Q(".057"))


if __name__ == "__main__":
    test_response(prices())
    compare()
