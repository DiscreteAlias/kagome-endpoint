"""Boundary norms, simultaneous transfers and exact row budgets."""
from fractions import Fraction as Q
from pathlib import Path
import sys


base = Path(__file__).resolve().parent
sys.path.insert(0, str(base.parent / "open-crossings"))
from verify import seam, four, enumeration
from layer import BONUS, UNIT

if not __debug__:
    raise RuntimeError("Enable assertions")


def packet():
    d = four.norms()
    den = sum(d.values())
    corr = {}
    for line in (base/"corr.dat").read_text().splitlines():
        m, j, value = map(int, line.split())
        assert (m, j) not in corr and 1 <= m <= 4
        corr[m, j] = value
    assert len(corr) == 24
    for (m, j), value in corr.items():
        assert value == corr[m, -j]
    rows = []
    for m in range(1, 5):
        g = Q(sum(abs(u) for (k, j), u in corr.items() if k == m), 24**2*den)
        rows.append(g*Q(d[5-m], den))
    assert 4*sum(rows) < Q(".063618") and 4*sum(rows[2:]) < Q(".000340")
    print("PASS departure costs / 1e12", [int(v*10**12)+1 for v in rows])


def high_returns():
    _, index, rows = enumeration()
    prices = [int(v) for v in (base.parent/"open-crossings"/"prices.txt").read_text().split()]
    assert len(index) == len(prices) == 1518 and len(rows) == 12359
    keys = {i: s for s, i in index.items()}
    guaranteed = {4: [6, 3, 1, 0], 5: [6, 5, 4, 3], 6: [6, 5, 4, 3]}
    checked = 0
    for row in rows:
        budget = sum(prices[i] for i in row) - 271400
        cost = Q(0)
        active = 0
        if len(row) == 4:
            for i in row:
                v, n, k, f, g, b, p = keys[i]
                if n < 4 or k != 3 or not p or n == b.bit_count():
                    continue
                # All three spectators persist after deleting the incident edges.
                assert n <= 6 and p == 1 and k == 3
                j = f.bit_count()
                active += 1
                assert active == 1
                count = min(6-j, 2*BONUS[n][j]*budget//UNIT**2)
                if not b:
                    assert count >= guaranteed[n][j]
                cost += Q(count*UNIT, 2*BONUS[n][j])
        assert Q(sum(prices[i] for i in row), UNIT) >= Q(".2714") + cost
        checked += int(cost > 0)
    assert checked == 3700
    print("PASS full transfer on", checked, "positive-cost four-mark price rows")


def exterior(q, c, surplus, a, b):
    t = seam.kernel(4)
    assert sum(t.values()) + q*seam.penalty({p: -z for p, z in t.items()}, q) < c
    for r in range(3, 11):
        s = seam.surplus(r, q)
        if r == 3:
            assert s - seam.debit(r, c+Q(".32")) - Q(".294801") > surplus
        else:
            assert s >= seam.debit(r, c)
    assert Q(6)*a*a <= Q(".057")*(Q(".2714")-c)
    assert b*b*Q(".063618") <= surplus*(Q(".297")-c)
    assert Q(".000340") <= surplus*(Q(".297")-c)
    print("PASS q <=", q, "all contact vectors with factors", a, b, "and filtered physical case")


if __name__ == "__main__":
    packet()
    high_returns()
    assert Q(".289")*4*Q(".868") >= 1
    assert Q(".129")**2 <= Q(".079992")*(Q(".409")-Q(".2522")+Q(".052"))
    assert Q(".01844")**2 > Q(".000340")
    assert Q(".018")**2/Q(".0192") + (Q(".009")+Q(".01844"))**2/Q(".0282") < Q(".0448")
    seam.load()
    exterior(*map(Q, (".00015", ".2522", ".0282", ".0135", ".14")))
    exterior(*map(Q, (".195", ".27134", ".0159", ".00075", ".08")))
