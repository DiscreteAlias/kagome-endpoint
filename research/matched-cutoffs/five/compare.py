"""Rational comparisons on the verified five- and six-mark records."""
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
base = Path(__file__).resolve().parent
log = (base / "exterior.log").read_text().splitlines()
assert "one and one 286752" in log
assert "zero and two 460299" in log
assert "other charge splits 548428" in log
assert "PASS five-mark one-plus-one trial below 0.34133 + 0.03082 q" in log


def separated(q):
    return F(".34133") + F(".03082") * q


data = []
for line in (base / "contact56.log").read_text().splitlines():
    if line.startswith("Norm "):
        mass, numerator, debit = map(int, line.split()[1::2])
        data.append((F(numerator, 2 * mass), F(debit, 21600 * mass)))
assert len(data) == 3
_, (e, b), (f, c) = data
s = F(".000051")
assert separated(F("3.85")) < F(".460299") < F(".548428")
assert separated(s) < F(".341332")
assert F(".359840") < e < F(".359841") and e + b*s < F(".359843")
assert f < F(".341647") and f + c*s < F(".341650")
assert e - 90*s > F(".355250")
r = F(".0002")
assert F(".359840") - 90*r > separated(r)
print("PASS selected five-mark trial above separation for q <= 0.0002")
