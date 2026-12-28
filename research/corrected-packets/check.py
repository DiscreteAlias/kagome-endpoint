"""Cross-check both plane tables, the released controls and the periodic sums."""
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError("enable assertions")

name = sys.argv[1]
if name == "triangle":
    counts = [10026, 28110]
    scale, corrections, diameter = 294, 27418, 4
    original = Fraction(444281162, 2700549781)
    corrected = Fraction(18422775382753, 117073330433277)
elif name == "mobile":
    counts = [600000, 1025445]
    scale, corrections, diameter = 611, 583474, 8
    original = Fraction(36264323207558, 284487583090485)
    corrected = Fraction(554530308640414106860, 4354528122459928705173)
    assert corrected < Fraction(51, 400)
else:
    raise ValueError("expected triangle or mobile")

here = Path(__file__).resolve().parent
rows = [s.split() for s in (here / (name + ".table")).read_text().splitlines()]
assert [(int(r[1]), int(r[2])) for r in rows if r[0] == "trial"] == [
    (0, counts[0]), (scale, counts[1])
]
assert [int(r[1]) for r in rows if r[0] == "corrections"] == [corrections]
d0, d = [int(r[1]) for r in rows if r[0] == "D"]
n0, n = [int(r[1]) for r in rows if r[0] == "N"]
assert d0 > 0 and d > 0
assert 0 < Fraction(n, 2*d) == corrected < original == Fraction(n0, 2*d0)

# Sum the five original columns at Delta = 1, keeping each displacement.
record = here.parents[1] / "records" / ("contract-" + name + ".log")
old = [s.split() for s in record.read_text().splitlines()]
assert [int(r[1]) for r in old if r[0] == "D" and len(r) == 2] == [d0]
released = {(int(r[1]), int(r[2])): sum(map(int, r[3:]))
            for r in old if r[0] == "shift"}
shifts = {}
totals = []
for row in rows:
    if row[0] == "shift":
        x, y, value = map(int, row[1:])
        assert (x, y) not in shifts
        shifts[x, y] = value
    elif row[0] == "N":
        if not totals:
            assert shifts == released
        assert all(shifts[-x, -y] == v for (x, y), v in shifts.items())
        totals.append(sum(shifts.values()))
        shifts.clear()
assert not shifts and totals == [n0, n]

sizes = []
for line in (here / (name + ".periodic")).read_text().splitlines():
    pair = line.split()
    assert pair[::2] == ["L", "diameter", "words", "skipped", "N", "D720720",
                         "pairs", "positive", "negative"]
    tab = dict(zip(pair[::2], map(int, pair[1::2])))
    sizes.append(tab["L"])
    assert tab["diameter"] == diameter and tab["skipped"] == 0
    assert tab["words"] == counts[-1]
    assert tab["D720720"] == d*720720 and tab["N"] == n
    crossed = (tab["pairs"], tab["positive"], tab["negative"])
    if name == "mobile" and tab["L"] == 9:
        assert crossed == (146, 44260595859456, -44260595859456)
    else:
        assert crossed == (0, 0, 0)
assert sizes == [9, 12, 15, 18]
print("PASS", name, counts, corrected, f"{Decimal(n) / (2*d):.17f}")
