"""Retain cancellations within each vertical displacement before taking absolute values."""
from collections import defaultdict
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
corr = defaultdict(int)
count = 0
for line in sys.stdin:
    m, tag, mass, *a = map(int, line.split())
    assert 1 <= m <= 4 and len(a) % 2 == 0 and mass > 0
    z = dict(zip(a[::2], a[1::2]))
    assert len(z)*2 == len(a)
    for j, u in z.items():
        for k, v in z.items():
            corr[m, j-k] += mass*u*v
    count += 1
assert count == 5925
for (m, d), v in sorted(corr.items()):
    assert v == corr[m, -d]
    print(m, d, v)
