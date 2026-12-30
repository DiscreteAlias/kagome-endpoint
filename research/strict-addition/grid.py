"""Rational verification of the coefficient and grid error in grid.md."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def log_bounds(x, n=160):
    # log x = 2 atanh((x-1)/(x+1)), x >= 1.
    t = (x-1)/(x+1)
    assert 0 <= t < 1
    lo = 2*sum(t**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo+2*t**(2*n+1)/((2*n+1)*(1-t*t))


assert (2+44)*log_bounds(Q(45))[1] < 4*44
K2 = sum(log_bounds(1+c)[1]**4 * (1+1/c)
         for c in (Q(44), Q(1), Q(1, 44))) / log_bounds(Q(44))[0]**4
k = Q("1.025")
assert K2 < k**2
print("PASS directional coefficient below 1.025")
# Grid and box errors using pi < 22/7.
assert k*(Q(2, 3)*2*Q(22, 7))**2 < 18
assert 18*10**6 < 4250**2
assert 4*4*2*k < 33
assert 2*k*Q(22, 7)**2 < 21
print("PASS grid coefficient 18, spatial coefficient 33 and limiting box coefficient below 21")
