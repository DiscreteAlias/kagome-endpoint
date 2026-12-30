"""Exact scalar certificates for the weighted box and the exterior alternative."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")


def bounds(x, n=160):
    t = Q(x-1, x+1)
    assert 0 <= t < 1
    lo = 2 * sum(t**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


lam = bounds(44)[0]
assert 46*bounds(45)[1] < 176
assert bounds(45)[1] < Q("1.01")*lam
steps = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
for axis in (0, 1):
    for side in (-1, 1):
        ratios = [Q(44)**(side*h[axis]) for h in steps]
        assert max(ratios) == 44 and sum(ratios) == 2*(45+Q(1, 44))

factor2 = (45+Q(1, 44))*bounds(45)[1]**4*45/(44**2*lam**4)
assert factor2 < Q("1.036")**2
assert Q("1.036")/(1-Q(".0505")**2/6)**2 < Q("1.037")
print("PASS four side weights and hyperbolic multiplier cost 1.037 eta^2")


def check(s, r, denominator, target, prob, loss):
    d, k = 64, 3
    assert s > d + 2*r
    assert 4*(d+1)**2 <= 44**k and r+1 > k
    eta = Q(1, denominator)
    assert 0 < eta <= Q(1, 10)
    cost = Q("1.037")*eta**2
    assert cost < target
    x = eta*(r+1-k)
    # Every omitted term is strictly positive.
    sh = sum(x**n/factorial(n) for n in range(1, 106, 2))
    assert cost/(target-cost)*Q(s+2, s-d-2*r)**2/sh**2 < prob < 1
    assert 4*129**2 <= 44**k and s > 128 + 2*r
    q128 = prob*Q(s-64-2*r, s-128-2*r)**2
    assert 4**2*128 < 48**2 and q128 < 1
    assert 48*q128/(65**2*(1-q128)) < loss
    print("PASS side", s, "error threshold", target,
          "mass ratio <", prob, "exterior cost <", loss)


check(4096, 1956, 60, Q("0.0003"), Q("5.9e-24"), Q("3.1e-25"))
check(65536, 31700, 1035, Q("1e-6"), Q("3.1e-22"), Q("3.8e-24"))
assert Q("1.77e-11")**2 > Q("3.1e-22")
assert max(7+2, 2*15+2) == 32
print("PASS sufficient overlap and coordinate diameter")
