"""One excess in the exterior, five marks shared between all regions."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import solve, svd, block_diag

home = Path(__file__).resolve().parent
sys.path.insert(0, str(home.parent / "matched-cutoffs" / "five"))
from frag5 import allmat, D
from continuum import gram, positive, rot
from rings import single, pair
from two_price import unit, certify

if not __debug__:
    raise RuntimeError("Enable assertions")


def dimer():
    # Variant of frag5.pair_prices, with one common singleton price.
    x, tau = 231000, 275000
    assert unit == 10**8
    for particles in (1, 3):
        A, d = single(particles)
        positive(10**6*A - 2*tau*np.diag(d))
    A, d = single(2)
    B, w, E = pair(3)
    C = np.column_stack(E)
    T = unit*B - 200*tau*np.diag(w)
    # Only proposal generation uses floating point.
    Z = C.T@solve(T/unit, C, assume_a='pos')
    U, s, V = svd(Z[:15, 15:])
    P = [Z[:15, :15]+(U*s)@U.T, Z[15:, 15:]+(V.T*s)@V]
    P = [np.rint((p+p.T)*(unit/12)+25*np.eye(15)).astype(np.int64) for p in P]
    assert all(-10**10 < int(p.min()) and int(p.max()) < 10**10 for p in P)
    certify(np.block([[T, unit*C], [unit*C.T, 6*block_diag(*P)]]))
    X = 144*(unit*A-200*x*np.diag(d))
    for h in range(3):
        R = rot(2, h)
        assert np.array_equal(R.T@R, 144*np.eye(15, dtype=np.int64))
        X -= R.T@(P[0]+P[1])@R
    positive(X)
    print("PASS charged singleton and dimer", x, tau)
    return [x, tau]


def neutral(t, expected):
    terms, rows, matrices = allmat([0], t)
    x = np.loadtxt(home/f"0{t}.txt", dtype=np.int64, ndmin=1)
    assert x.shape == (len(terms),) and -10**7 < x.min() <= x.max() < 10**7
    for H, d, ix in matrices:
        assert 0 < d.min() <= d.max() <= 12 and abs(H).max() <= 10000
        gram(10**6*H - 2*np.diag(d*x[ix]))
    prices = [min(sum(int(x[i]) for i in row) for q, row in rows if len(row) == j)
              for j in range(1, t+1)]
    assert prices == expected
    print("PASS neutral", t, "slots, rows, matrices", len(x), len(rows), len(matrices), prices)
    return prices


def mix(a, b, r):
    return [((1000-r)*x+r*y)//1000 for x, y in zip(a, b, strict=True)]


def channels():
    # Previous integer certificates for K4, K3, K1. See README for the replays.
    charged = [mix([143430, 51859, 17808, -95208], [143430, 99859, 10801, -932248], 257),
               mix([141900, 141900, 150000], [187000, 145000, 55000], 313),
               dimer(), [381966]]
    empty = [neutral(4, [56866, 58375, -34743, -181701]),
             neutral(3, [124856, 46197, -85947]),
             neutral(2, [201069, 68857]), [500000]]
    floors = []
    for m in range(2, 6):
        terms = [charged[m-i-1][i-1]+empty[i-1][m-i-1] for i in range(1, m)]
        print("PASS total marks", m, "joint prices by increasing charged grade", terms)
        floors.append(min(terms))
    assert floors == [200296, 189051, 189067, 189053]
    assert max(floors) < min(276800, 548428)
    return floors


def gaps(S):
    out = {}
    for i in (0, 1):
        values = sorted({x[i] for x in S})
        for a, b in zip(values, values[1:]):
            if b-a > 1:
                out[i, frozenset(x for x in S if x[i] <= a)] = b-a-1
    return out


def sample():
    pts = list(product((0, 1, 3), (0, 2, 5)))
    for m in range(2, 5):
        for points in combinations(pts, m):
            S = frozenset(points)
            raw = gaps(S)
            for x, (a, b) in product(points, D):
                y = (x[0]+a, x[1]+b)
                if y in S:
                    continue
                changed = gaps(S | {y})
                assert all((x in A) == (y in A) for i, A in changed)
                padded = {(i, A-{y}): v for (i, A), v in changed.items()}
                assert len(padded) == len(changed) and padded.keys() <= raw.keys()
                assert sum((v-padded.get(k, 0))**2 for k, v in raw.items()) <= a*a+b*b
    assert sum((a*a+b*b)**2 for a, b in D) == 12
    print("PASS gap matching examples and six direction weights")


def localization(floors, radius, price):
    # Pivots of the four-grade comparison at the proposed lower bound.
    v = F(floors[0]-price, 10**6)
    assert v > 0
    for j in range(2, 5):
        a2 = F(6*j*(j+1)*j*(j-1), ((radius-j+1)*(radius-j))**2)
        v = F(floors[j-1]-price, 10**6) - a2/(4*v)
        assert v > 0
    print("PASS diameter at least", radius, "floor", price, "/ 1e6")


prices = channels()
sample()
for test in [(22, 127060), (24, 138470), (32, 162750), (64, 183180), (40961, 189050)]:
    localization(prices, *test)
