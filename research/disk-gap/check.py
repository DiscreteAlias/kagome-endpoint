"""Arithmetic checks for the disk estimate. The stability proof is in README.md."""
from fractions import Fraction as Q
from math import comb, prod

for b in range(3, 22):
    for J in (1, 2, 7, 23, 50):
        weight = prod(Q((b+j)**2, j*(2*b+j)) for j in range(1, J+1))
        correction = prod(Q(J+j, J+b+j) for j in range(1, b+1))
        assert weight == comb(2*b, b)*correction <= 4**b

# Use 0.69 < log(2) < 0.70 and pi < 22/7.
assert 2*Q(22, 7) + Q(1, 5) < 10*Q(69, 100)
assert 4*7**2 + 4 + Q(2, 3) < 201 < 300*Q(69, 100)
assert Q(201, 1024) < Q(1, 5)
L = 6 * 2**100
N = 4*(L+1)**2
lo, hi = 0, N
while hi-lo > 1:
    mid = (lo+hi)//2
    if 4*mid**3 >= 25*(L+1)**2:
        hi = mid
    else:
        lo = mid
b = hi
assert 4*(b-1)**3 < 25*(L+1)**2 <= 4*b**3
assert N <= b**3 < 2**208
assert 12*b < Q(76, 5)*2**69
assert 2**41*L**2 < 2**250
assert 250 + 100*208*2**208 < 2**230
assert 12*b + 300 + 230 < 2**73
print("PASS disk constants and sample history products, b =", b)
