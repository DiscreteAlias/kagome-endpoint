"""Check the removal constants and evaluate the saved neutral quotient."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")


def test_ring():
    # Twice the matrix of a one-mark double occupation, H in physical units.
    weights = [0, 382, 1000, 1236]
    totals = [[0]*6 for _ in range(2)]
    for i, j in combinations(range(6), 2):
        def sep(a, b):
            return min((a-b) % 6, (b-a) % 6)
        s = sep(i, j)
        g = int(s == 1)
        totals[g][i] += 1
        totals[g][j] += 1
        diagonal = 2 + g
        row = 0
        for x, y in [(i, j), (j, i)]:
            for step in [-1, 1]:
                z = (x+step) % 6
                if z != y:
                    row += weights[sep(z, y)]
        assert 2*(diagonal-F(".38"))*weights[s] > row
    assert totals == [[3]*6, [2]*6]
    assert 2*3 == 6 and F(2*2, 6) == F(2, 3)
    print("PASS all 15 double-occupation rows and both incidence counts")


def constants():
    a, t = F(".38"), F(".128")
    assert F(51, 400) < t < a
    assert (a-t)**2/a > F(1, 6)
    x, y = F("1.082"), F("1.08")
    assert x/(x-1)*F(2, 3)-1/t <= x
    assert y*F(4, 9) == F(".48")
    assert y/(y-1)*F(5, 9)-1/t <= F(".48")
    assert (6*x+F(".48"))/7 == F(249, 250)
    assert F(4896, 2500000) < F(1, 500)
    print("PASS projection loss at most 249/250 of the available linear term")


def packet():
    rows, d, entries = None, {}, {}
    for line in Path(__file__).with_name("result").read_text().splitlines():
        tag, *fields = line.split()
        z = list(map(int, fields))
        if tag == "rows":
            assert rows is None and z == [264181]
            rows = z[0]
        elif tag == "D":
            j, v = z
            assert j not in d and v > 0
            d[j] = v
        else:
            assert tag == "N"
            i, j, a, b, v = z
            assert (i, j, a, b) not in entries
            entries[i, j, a, b] = v
    assert rows and set(d) == set(range(1, 7))
    assert all(i in d and j in d and abs(i-j) <= 1 and
               entries[j, i, -a, -b] == v for (i, j, a, b), v in entries.items())
    energy = F(sum(entries.values()), 2*sum(d.values()))
    assert energy == F(1645724393550166802, 30347357356841805747)
    assert energy < F(".054229578352")
    assert energy+F(".12609228080457") < F(".180321859157")
    print("PASS", rows, "neutral rows, energy", energy)


test_ring()
constants()
packet()
