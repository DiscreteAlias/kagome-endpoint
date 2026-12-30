"""Finite consistency checks for the removal proof. Run with Python 3."""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def transpose(a):
    return list(zip(*a))


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in transpose(b)] for row in a]


def add(*args):
    return [[sum(col) for col in zip(*rows)] for rows in zip(*args)]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def removal(i):
    return [[int(j & (1 << i) and j == k+(1 << i)) for j in range(8)]
            for k in range(8)]


b = [removal(i) for i in range(3)]
Q = add(*b)
H = mul(transpose(Q), Q)
V = [[int(i == j)*(i.bit_count()*(i.bit_count()-1)) for i in range(8)]
     for j in range(8)]


def D(A, x):
    return mul(transpose(x), add(mul(A, x), scale(-1, mul(x, A))))


# Twice the Hamiltonian, check the constant and linear terms separately.
for A, coefficient in [(H, 1), (V, 2)]:
    ring = add(D(A, b[0]), D(A, b[1]))
    bridge = D(A, b[2])
    assert add(ring, bridge) == scale(-coefficient, A)
    for B in (ring, bridge, transpose(ring), transpose(bridge)):
        # Vacant facing pair or the alternating difference. Bridge empty.
        assert all(row[0] == 0 and row[1] == row[2] for row in B)
print("PASS grouped triangle commutator and adjoint on the reference")

assert (6*9)**2 * 128 <= (2*306)**2
assert 306 * 32 // 2 == 4896
assert 8*306*48 == 117504 and 306*24 == 7344
for i, j in product(range(-1, 2), repeat=2):
    if (i, j) == (0, 0):
        continue
    for s in range(1, 12):
        count = sum({max(abs(x), abs(y)), max(abs(x-i), abs(y-j))} == {s, s+1}
                    for x, y in product(range(-s-1, s+2), repeat=2))
        assert count <= 16*s
print("PASS constants and sample square shells")
