"""Exact constants for windows.md, exterior.md and sparse-removal/exceptional.md."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")

# Normalize all exceptional counts by Gamma times the energy.
u = Q(1, 2**200)
f = (2**63 + 2**92*u)/(1-Q(1, 2**26))
z = f/2**99 + 2**19*u
h = 2**19 - 1
V = 1 + 3*h*(h+1)
c, kappa = Q("6.63"), 44**2
assert c**2 < 44
tail = c**(-65)*(65*c/(c-1) + c/(c-1)**2)
assert 10/(kappa*c) < 1
assert sum(Q(10**j, factorial(j)) for j in range(20)) > 20000

energy, defect = 202, Q("2.01")
A = 2*(energy*u + defect*(f/V+z))
B = 2*(energy*20*u/(kappa*(c-1)) +
       defect*((128+2*h)*f/V + 128*z + 20*tail*(f+z)/kappa))
factor = Q(".1261")*Q(20000, 19999)/2**25
assert factor*Q(8, 3)*A < Q(".451")
assert factor*(13*A+B) < 178000
assert Q("1.481")*Q(27, 4)*Q(".451")**2 < Q("2.04")
assert Q("2.04")/(1-Q(178000, 2**20))**3 < Q("3.57")
print("PASS sampled strips, retained mass and optimized fixed-square error")

assert f+z < 2**96
assert (1+Q(4, 1000))**2 < Q("1.01")
assert 22*u+Q("2.1")*(Q("1.01")*(f/V+z)+Q(1, 16)) < 2**25
assert 9*1001 < 44**10 and Q(1002, 1001)**100 < 44
assert 9 + (8*(2**30+2)+4)/Q(".99")**2 < Q("8.25")*2**30
assert Q("1.8")*Q("8.25")*2**25*2 < 2**30
assert 2*9*49*2**25 < 2**35
for k in range(1, 10):
    # Integer and nonintegral coarse coordinates. Count all shifted boxes.
    for j in range(1, 6):
        for x in (Q(0), Q(1, 3), Q(2, 3)):
            assert sum(i-j <= x < i+k+j for i in range(-j-k, j+1)) == k+2*j
        assert (k+2*j)**2-(k+2*j-2)**2 == 8*j+4*k-4
print("PASS enlarged boxes, shell count, strict increment with exponent 2^30 Gamma")

# L'_2 > R_2 > 2^96 suffices to place sigma below both comparison scales.
assert 2**35 * (2**96)**2 > 4 + 9*2**96
assert Q(".126092286443") + Q(1, 2**35) < Q(".1261")
assert Q("3.57")/9 < Q(1, 2) and 3*33 == 99
print("PASS exterior radius and relative-diameter estimate")
