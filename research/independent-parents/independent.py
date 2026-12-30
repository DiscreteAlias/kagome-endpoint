"""Actor checks for opening every independent parent in two columns."""
from fractions import Fraction as Q
from pathlib import Path
import sys

import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "five-contact"))
from layer import D, BONUS, UNIT, certify, form, gram

assert UNIT == 10**6
# At a fixed actor retain any subset of the six single-bridge sectors.
# At a degree-two hub the two directions cannot be consecutive.
for mask in (63, 5, 9):
    for n in range(2, 8):
        A, B = form(mask, n)
        ix = np.flatnonzero(B.diagonal() >= 2*n-3) if mask == 63 else np.arange(len(B))
        extra = BONUS[n][1] if mask != 63 and n in BONUS else 0
        Z = UNIT*A - 160000*B - 2*extra*np.eye(len(A), dtype=np.int64)
        gram(Z[np.ix_(ix, ix)])
    print("PASS local charge floor 0.16 and central gains, mask", mask)

# Check the possible extensions by a single leaf, allowing both initial spans.
def adj(i, j):
    return (D[i][0]-D[j][0], D[i][1]-D[j][1]) in D

pairs = set()
for m in range(1, 64):
    J = [i for i in range(6) if (m >> i) & 1]
    if any(adj(i, j) for i in J for j in J):
        continue
    X = {0} | {D[i][0] for i in J}
    if max(X)-min(X) <= 1:
        assert len(J) <= 2
        if len(J) == 2:
            pairs.add(min(J[1]-J[0], 6-(J[1]-J[0])))
assert pairs == {2, 3}
for sign in (-1, 1):
    J = [i for i in range(6) if D[i][0] == sign]
    assert len(J) == 2 and adj(*J)
print("PASS two-column hubs and unique inward neighbor in the third column")

p = {}
for key, target in [((False, 0), 139850), ((True, 0), 139850),
                    ((False, 1), 97115), ((True, 1), 71138)]:
    value, _ = certify(*key, 140000)
    assert value >= target
    p[key] = Q(target, UNIT)

# Keep the other four prices. On the middle actor q_x >= -1/2.
left = 2*Q(".14") + p[True, 1] + 3*p[True, 0] - Q(".4") - Q(".01")
assert left == Q(".360688") > Q(".32") > Q(".27134")
assert (Q(".32")-Q(".2522"))*(Q(".2714")-Q(".2522")) > Q(".036")**2
assert (Q(".297")-Q(".2522"))*(Q(".2714")-Q(".2522")) > Q(".0293")**2
print("PASS remaining third-column floor", left, "and joint threshold")
