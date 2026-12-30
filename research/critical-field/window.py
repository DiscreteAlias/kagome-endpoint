"""Compact-packet lower pressure bound using the checked contraction table."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python assertions")

source = Path(__file__).resolve().parents[1] / "expanded-packet" / "result"
raw = source.read_bytes()
assert sha256(raw).hexdigest() == "a464942b0432491f4de3c481f8983c4e31a1ee4fdec3523f324be1c1ff43e23e"

t = 119
b = t + 24
w = [j * (t + 1 - j) for j in range(1, t + 1)]
g = [sum(x * y for x, y in zip(w, w[k:])) for k in range(t)]
N = D = 0
for line in raw.decode().splitlines():
    row = line.split()
    if row[0] == "D":
        D += int(row[2]) * g[0] ** 2
    elif row[0] == "N":
        x, y, z = map(int, row[3:])
        N += z * g[abs(x)] * g[abs(y)]
    else:
        assert row == ["rows", "1765390"]
E = F(N, 2 * D)
mu = F(127, 1000)
u = F(126405, 10**6)
assert E < F(126675, 10**6) < mu
assert (mu - E) / (mu * 9 * (2 * b - 1)**2) > F(1, 300000000)
assert (mu - u) / (mu * 27 * b**2) > F(1, 300000000)
assert (mu - E) / (mu * 9 * b**2) > F(1, 80000000)
tau = F(2849386, 10**6)
h0 = F(98, 100)
edge = u + (1 - h0) / tau
a = 1 + tau * (u - F(133, 1000))
assert a > h0 and 2 * (a - h0) / (9 * a) > F(1, 4000)
print("PASS compact energy", E)
print("PASS threshold", edge)
print("PASS intermediate magnetization interval")
