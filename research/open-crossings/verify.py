"""Integer certificate for every contact with an occupied seam at span three."""
from fractions import Fraction as Q
import importlib.util
import numpy as np

from stars import base, enumeration, matrices
from continuum import gram, positive
from direct import form
from rings import V1

if not __debug__:
    raise RuntimeError("Enable assertions")


def module(name):
    spec = importlib.util.spec_from_file_location(name, base.parent/name/"verify.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


four = module("four-contact")
seam = module("overlap")
unit = 10**6


def leaf():
    # Four available bridge directions {0,1,4,5}, two particles.
    H, _ = form(51, 2)
    bits = [j for j in range(4096) if j.bit_count() == 2 and (j >> 6) & ~51 == 0]
    L = np.zeros((len(bits), 2), dtype=np.int64)
    for col, b in enumerate((1, 32)):
        for j in range(6):
            L[bits.index(64*b + 2**j), col] = (-1)**j
    assert len(bits) == len(H) == 45
    assert np.array_equal(L.T @ L, 6*np.eye(2, dtype=np.int64))
    # Half weight for an isolated vertical bridge, full weight otherwise.
    w = [1 if b >> 6 in (2, 16) else 2 for b in bits]
    positive(375*H + 60*np.diag(w) - 46*L @ L.T)
    print("PASS outer leaf, 45 states, allowance .16, lower bound .368")


def verify(x, roots, index, rows):
    assert x.shape == (1518,) and np.max(abs(x.astype(object))) < 20*unit
    for root in roots:
        A, d, ids, O = matrices(root, index)
        assert 1 <= d.min() and d.max() <= 12
        assert A.shape == O.shape and max(abs(A).max(), abs(O).max()) < 10000
        gram(unit*A - 600000*O - np.diag((2*x[ids]+1)*d))
    floors = [min(sum(int(x[i]) for i in row) for row in rows if len(row) == m)
              for m in range(1, 5)]
    print("PASS modified star floors / 1e6", floors)
    assert min(floors) >= 271400


def boundary(x, index):
    # A product return has no occupied crossing. Thus use class 1.
    class Zero:
        def __getitem__(self, key):
            return 0

    def reduced(n, k, F, G):
        A, d, ids, O = matrices((1, n, k, F, G), index)
        H, lookup = four.reduced(n, k, F, G, Zero())
        assert np.array_equal(H, unit*A)
        return H - 600000*O - 2*np.diag(d*x[ids]), lookup

    # Same two-anchor estimate as four-contact, with the modified remainders.
    data = four.sources()
    d = four.norms()
    den = sum(d.values())
    bound = 0
    for r, value in [(1, 75136), (2, 78957), (3, 78921)]:
        for h in (0, 1, 32, 33):
            if h.bit_count() >= r:
                continue
            for g in (0, 1, 32, 33):
                if g & ~h:
                    continue
                B = np.zeros((2, 2), dtype=object)
                for (n, k, F, G), L in data.items():
                    if r+k <= 3:
                        A, look = reduced(n, k+r, F|h, G|g if n <= 3 else 0)
                        B += four.response(A, look, L)
                T = 2*den*value*np.eye(2, dtype=object) - unit**2*B
                assert T[0, 0] > 0 and T[1, 1] > 0 and T[0, 1] == T[1, 0]
                assert T[0, 0]*T[1, 1] > T[0, 1]**2
        print("PASS spectator", r, "response <", value, "/ 1e6")
        bound += 4*Q(d[r]*value, den*unit)
    print("PASS total product-core cost <", int(bound*unit)+1, "/ 1e6")
    return bound


def path():
    data = [list(map(int, row.split())) for row in (base/"path.dat").read_text().splitlines()]
    assert data[0] == [63237962, 0, 0, 64] and len(data) == 6
    for j, row in enumerate(data[1:], start=1):
        assert row[1:] == [0, 0, 64, 1, 0, 1 << j]
    value = sum(row[0]*int(V1[0, j]+V1[1, j]) for j, row in enumerate(data))
    assert value == 3356
    print("PASS two unprotected extremes, seam emission", value)


def main():
    path()
    leaf()
    roots, index, rows = enumeration()
    assert (len(roots), len(index), len(rows)) == (296, 1518, 12359)
    print("PASS 172 patterns, 296 stars, 1518 prices, 12359 sums")
    x = np.loadtxt(base/"prices.txt", dtype=np.int64)
    verify(x, roots, index, rows)
    cost = boundary(x, index)
    seam.load()
    t = seam.kernel(4)
    q = Q(".195")
    c = sum(t.values()) + q*seam.penalty({d: -z for d, z in t.items()}, q)
    assert c < Q(".2714")
    print("PASS q <= .195, C upper / 1e12", int(c*10**12)+1)
    factor = Q("1.02")**2
    assert factor/(Q(".5")+Q(".368")) < Q("1.2")
    for r in range(3, 11):
        shift = c + (Q(".32") if r == 3 else 0)
        debit = seam.debit(r, shift)
        m = seam.surplus(r, q) - factor*(debit + (cost if r == 3 else 0))
        assert m >= 0
        print("PASS span", r, "remaining / 1e12", int(m*10**12))
        if r == 3:
            assert m > Q(".0013") and debit < Q(".067237") and cost < Q(".294801")
    print("PASS unprotected crossings, all three couplings through 1.02")


if __name__ == "__main__":
    main()
