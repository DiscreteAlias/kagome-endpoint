"""Check scalar factors exactly and sample the single-group geometry."""
from fractions import Fraction as Q
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")

steps = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def dist(x, y):
    return max(abs(x), abs(y), abs(x+y))


def shells():
    counts = [0] * 41
    for x, y in product(range(-40, 41), repeat=2):
        r = dist(x, y)
        if r > 40:
            continue
        counts[r] += 1
        ratios = [Q(44)**(r-dist(x+a, y+b)) for a, b in steps]
        assert max(ratios) <= 44 and sum(ratios) <= 2*(45+Q(1, 44))
        assert [ratios.count(Q(44)**j) for j in (-1, 0, 1)] in (
            [6, 0, 0], [3, 2, 1], [2, 2, 2])
    assert counts == [1] + [6*j for j in range(1, 41)]
    assert 6/(1-Q(1, 44))**2 < 7


def band(s, d):
    # Depth is positive in Z and nonpositive outside. An active word
    # has no marks at distances 1 through d+1 from the complement.
    def depth(x, y):
        return min(x+1, y+1, s-x, s-y)

    assert max(dist(i-s//2, j-s//2) for i, j in product(range(s), repeat=2)) <= s
    for x, y in product(range(-2, s+2), repeat=2):
        t = depth(x, y)
        if 0 < t <= d+1:
            continue
        for a, b in steps:
            u = depth(x+a, y+b)
            if t > d+1:
                assert u > d
            else:
                assert u <= 1


def log_bounds(x, n=160):
    t = Q(x-1, x+1)
    lo = 2*sum(t**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


def constants():
    lam = log_bounds(44)[0]
    hi = log_bounds(45)[1]
    assert 46*hi < 176 and hi < Q("1.01")*lam
    assert (45+Q(1, 44))*hi**4*45/(44**2*lam**4) < Q("1.036")**2
    assert Q("1.036")/(1-Q(".0505")**2/6)**2 < Q("1.037")
    # For 0 <= t < 1, exp(t) <= (1-t)^{-1}.
    a = Q(1, 4096)
    assert Q("1.037")/(1-Q(".505")*a)/(1-(Q(".2525")*a)**2/6)**2 < Q("1.038")
    assert sum(Q(1, factorial(j)) for j in range(10)) + Q(2, factorial(10)) < Q("2.72")
    # log_44(s)/s decreases at s >= 4096.
    assert 44**3 > 4096
    assert (6+a*a)*Q("2.72")/(1-6*a) < 17


def run(s, d, r, k, m, mv, delta, p, q):
    assert s >= 4096 and s > d+2*r
    for denom, normalized, target in ((m, False, p), (mv, True, q)):
        if target is None:
            assert not normalized and denom is None
            continue
        width = 0 if normalized else d
        t = r-width
        margin = 7 if normalized else k
        assert t > margin and 44**margin >= 4*s*(width+1)*7*t
        eta = Q(1, denom)
        assert 0 < eta <= Q(1, 10)
        if normalized:
            cost = Q("1.038")*(eta+Q(1, 2*s))**2
            factor = 17*Q("2.72")
        else:
            cost = Q("1.037")*eta**2
            factor = 1
        assert 0 < cost < Q(delta)
        x = eta*(t-margin)
        # Strict lower sum of sinh(x).
        sh = sum(x**j/factorial(j) for j in range(1, 106, 2))
        U = (s-d-2*r)**2*sh**2
        assert factor*s**2*cost/(U*(Q(delta)-cost)) < Q(target)
    print("PASS side", s, "group diameter", d, "count", p, "normalized", q)


if __name__ == "__main__":
    shells()
    for args in [(9, 0), (9, 1), (13, 2), (20, 4)]:
        band(*args)
    constants()
    print("PASS shells, two-sided band protection and opening constants")
    run(4096, 64, 1956, 7, 60, 60, ".0003", "5.8e-23", "5.2e-22")
    run(65536, 64, 31700, 8, 1035, 1044, "1e-6", "3.5e-22", "2.4e-20")
    run(65536, 4096, 29675, 9, 1040, 1045, "1e-6", "4.1e-17", "1.13e-18")
    run(65536, 16384, 23525, None, None, 1051, "1e-6", None, "1.4e-13")
    run(65536, 32768, 15320, None, None, 1064, "1e-6", None, "7.6e-7")
    run(65536, 40960, 11208, None, None, 1080, "1e-6", None, ".0016")
    assert Q("1.07e-8")**2 > 100*Q("1.13e-18")
    for q, root, loss in [("2.4e-20", "1e-6", "2.41e-24"),
                          ("1.13e-18", "1e-6", "1.14e-22"),
                          ("1.4e-13", "1e-5", "1.41e-17"),
                          ("7.6e-7", ".009", "7.74e-11"),
                          (".0016", ".4", "4.45e-7")]:
        rho = 100*Q(q)
        assert rho <= Q(root)**2 < 1
        assert Q("1e-6")*rho/(1-Q(root))**2 < Q(loss)
    print("PASS overlap and exterior deductions for 100 squares")
    rho = (10**14*Q("2.4e-20") + 10**12*Q("1.13e-18") +
           10**7*Q("1.4e-13") + 100*Q("7.6e-7"))
    assert rho < Q(".009")**2
    assert Q("1e-6")*rho/(1-Q(".009"))**2 < Q("8.3e-11")
    print("PASS simultaneous deletions")
