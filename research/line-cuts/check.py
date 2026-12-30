"""Check the constants in the moving-grid estimate by rational arithmetic."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def log_bounds(x, n=160):
    t = (x - 1)/(x + 1)
    assert 0 <= t < 1
    lo = 2*sum(t**(2*i + 1)/(2*i + 1) for i in range(n))
    return lo, lo + 2*t**(2*n + 1)/((2*n + 1)*(1 - t*t))


kappa = 44**2
c0, c1 = Q("6.63"), Q("6.64")
assert c0**2 < 44 < c1**2
assert 2*(
    2050*(1 + 2/(kappa*(c0-1)))*Q(1, 2**96) +
    Q(2049, 1024)*(1 + 12/(kappa*c0))*(1 + 2*c0/(kappa*(c0-1)**2))
) < 2*Q("2.01")
print("PASS conservative soft line bound")

lam = log_bounds(Q(44))[0]
g2 = lambda c: log_bounds(1+c)[1]**4*(1+1/c)
assert 46*log_bounds(Q(45))[1] < 176
assert (4*g2(Q(44))+2*g2(c1))/(2*lam**4) < Q("1.481")**2
print("PASS weighted opening cost 1.481")

mass = 1 - (Q(8, 3)+Q(13, 120)) * Q("2.01") * Q(".1261")
assert Q("1.481") < 5*mass
print("PASS fixed-square error coefficient 5")

# All costs and expected counts below are expressed per Gamma times energy.
tau = 2**20
assert 2*(tau-(tau//2+1)-64)+1 == tau-129
assert 2*(6*2**100)**2 >= 3*2**200
u = Q(1, 2**200)
f = (2**63 + 2**92*u)/(1 - Q(1, 2**26))
z = f/2**99 + 2**19*u
tails = lambda n: c0**(-n)*(n*c0/(c0-1) + c0/(c0-1)**2)
a = Q(1, tau-129) + 2*tails(65)/kappa
b = 1 + 2*tails(1)/kappa
assert 2*(2050*(1+2/(kappa*(c0-1)))*u
          + Q(2049, 1024)*(1 + 12/(kappa*c0))*(a*f+b*z)) < Q("2.01")*2**44
print("PASS sharper soft line bound")

assert Q(1, 2**52) - Q(2**21, 2**100-1) > 0
assert 2**41 > 10**9*(2**11 + 2**39*u/(1-Q(1, 2**100)))
print("PASS unrestricted energy per excess at fixed Gamma")
