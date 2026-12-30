"""Scalar and small geometric checks accompanying the analytic argument."""
from fractions import Fraction as Q
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")

assert 3*Q("1.025")**2 < Q("1.8")**2
assert 4 + 3*Q("2.65")*4 < 9*4 and Q("2.65")**2 > 7
assert 9*5 <= 44**2
assert 8*Q(44, 43) < 9 and 8*Q(44, 43**2) < 9
assert 9+48*Q("1.10") <= 12*6
assert sum(Q("1.10")**i / factorial(i) for i in range(8)) > 3
assert Q("1.8")*60*91/20000 < Q(1, 2)
assert 2*9*49*91 < 81000
assert 27*4 == 108 and 2*4 == 8

for r in range(2, 9):
    for a, b in product(range(r), repeat=2):
        hit = {((a+i)//r, (b+j)//r) for i, j in product(range(-r, r+1), repeat=2)}
        assert len(hit) <= 9
    for d in range(r+1, 4*r):
        assert (r+2*d)**2-(r+2*d-2)**2 <= 12*d

print("PASS sparse removal constants, box multiplicities and shell counts")
