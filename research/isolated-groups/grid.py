"""Exact rounding of the two-projection estimates."""
from fractions import Fraction as Q
from math import factorial
from check import constants

if not __debug__:
    raise RuntimeError("Enable assertions")
T = 65537
delta = Q("1e-6")
# Number of intervals, diameter, reciprocal rate (0 denotes linear), upper mass.
tests = [
    (1, 32768, 1055, "3.46e-9"),
    (1, 40960, 1071, "7.74e-6"),
    (2, 64, 1055, "9.13e-10"),
    (2, 4096, 1062, "4.15e-8"),
    (2, 16384, 1109, ".00365"),
    (3, 64, 1079, "1.152e-5"),
    (3, 4096, 1099, ".00047"),
    (4, 64, 1109, ".000962"),
    (5, 64, 1148, ".01131"),
    (7, 64, 1278, ".1353"),
    (10, 64, 1953, ".5745"),
    (12, 0, 0, ".8367"),
    (13, 0, 0, ".9823"),
]


def mass(n, d, m, target):
    k = 0
    while 44**k < 5*n*n*(d+1)**2:
        k += 1
    assert k >= 1 and 4*44 < 5*(44-1)
    h = (Q(T, n)-d-2*k-1)/2
    assert h > 0
    if m:
        eta = Q(1, m)
        K = Q("1.037")*eta**2
        assert 0 < eta <= Q(".1") and 0 < K < delta
        sh = sum((eta*h)**j/factorial(j) for j in range(1, 106, 2))
        U = (Q(2*n, T)**2/2)*((sh/eta)**2-h*h)
        bound = K/((delta-K)*U)
    else:
        U = Q(2*n, T)**2*h**4/6
        bound = Q("1.036")/(delta*U)
    assert 0 < bound < Q(target) < 1
    print("PASS", n, d, m, k, target)
    return Q(target)


def combine(q, pairs, bound, root, loss):
    # Also use the four rows checked together in check.py.
    rho = Q(".000081") + sum(q[p] for p in pairs)
    assert rho < Q(bound) <= Q(root)**2 < 1
    assert delta*rho/(1-Q(root))**2 < Q(loss)
    print("PASS joint exclusions", pairs, "loss", loss)


constants()
q = {(n, d): mass(n, d, m, target) for n, d, m, target in tests}
assert Q("3.03e-5")**2 > q[2, 64]
combine(q, [(1, 40960), (2, 4096), (3, 64)], ".000101", ".0101", "1.04e-10")
combine(q, [(1, 40960), (2, 16384), (3, 4096), (5, 64)], ".01552", ".1246", "2.03e-8")

assert 44**7 >= 5*T*T
for d, guess in [(0, "13.06"), (64, "12.74"), (1024, "9.48"), (4096, "5.56")]:
    n = Q(guess)
    assert T > n*(d+15)
    assert (T-n*(d+15))**4 > 24*n*n*T*T*Q("1.036")/delta
    print("PASS expected projection cover at diameter", d, "above", guess)
