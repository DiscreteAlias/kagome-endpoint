"""Check the two cutoff boundaries by counting all remaining occupancies."""
from fractions import Fraction
from math import comb


def weight(n, a, b):
    return comb(n, a)*comb(n-a, b)*2**(a+b)*3**(n-a-b)


def test(n):
    m = n//2
    def allowed(a, b):
        return a <= m and b <= m and a+b < n
    den = sum(weight(n, a, b) for a in range(n+1) for b in range(n-a+1)
              if allowed(a, b))
    num = 0
    for a in range(n):
        for b in range(n-a):
            diff = int(allowed(a, b))-int(allowed(a+1, b))
            assert bool(diff) == ((a == m) or (a == m-1 and b == m))
            num += 3*n*weight(n-1, a, b)*diff**2
    assert num == 3*n*comb(n-1, m)*(2**m*5**(m-1)+2**(n-1))
    assert den == 7**n-2*sum(comb(n, j)*2**j*5**(n-j)
                            for j in range(m+1, n+1))-comb(n, m)*2**n
    return Fraction(num, den)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert test(6) == Fraction(4640, 11369)
    assert test(14) == Fraction(16081601536, 71805442057)
    for n in range(2, 41, 2):
        test(n)
    print("PASS seam counterexamples through 40 edges")
