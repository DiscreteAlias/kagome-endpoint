"""Geometry and scalar checks for the local collar estimates, outside Lean."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def sub(x, y):
    return (x[0]-y[0], x[1]-y[1])


steps = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def fine(x):
    return (x[0]-x[1], x[0]+2*x[1])


def zero(x):
    i, j = x
    assert (i-j) % 3 == 0
    return ((2*i+j)//3, (j-i)//3)


def neighbors(y, color):
    v = add(fine(y), steps[color-1])
    ring = [add(v, d) for d in steps]
    A = [zero(w) for w in ring if (w[0]-w[1]) % 3 == 0]
    assert len(A) == 3 and all(sub(x, y) in steps for x in A for y in A if x != y)
    return set(A)


def square(b, h):
    return set(product(range(1-h, b+h+1), repeat=2))


assert neighbors((0, 0), 1) == {(0, 0), (1, 0), (1, -1)}
assert neighbors((0, 0), 2) == {(0, 0), (1, 0), (0, 1)}

# Project an explicit event at b=h=1 with the core edge choice fixed.
core, box = square(1, 0), square(1, 1)
collar = box-core
users = (box | {(-1, 1)}) - {(0, 1), (1, 1)}
assert all((1, 1) in neighbors(x, 1) for x in ((0, 1), (1, 1)))


def terms(A, C):
    if not A:
        assert not C
        yield 1
        return
    x = min(A)
    v = add(fine(x), steps[0])
    for y in neighbors(x, 1) & C:
        i = steps.index(sub(fine(y), v))
        j = steps.index(sub(v, fine(y)))
        for sign in terms(A-{x}, C-{y}):
            yield sign*(-1)**(i+j)


signs = list(terms(users, collar))
assert signs and abs(sum(signs)) == len(signs)
print("PASS fixed exterior sample, nonzero collar projection, terms", len(signs))

# Check both lists of shifted rings without assuming a spin can be shared.
for k in (2, 4, 16, 32):
    C = square(2*k+2, 2)-square(2*k+2, 0)
    used = set()
    for color in (1, 2):
        for j in range(2+(color-1)*k, 2+color*k):
            x = (-1, j)
            v = add(fine(x), steps[color-1])
            edges = {frozenset((v, add(v, d))) for d in steps}
            assert edges.isdisjoint(used) and neighbors(x, color) <= C
            used.update(edges)
print("PASS disjoint shifted-ring projectors")


def rays(b, t, n):
    touched = set()
    count = 0
    for j in range(3, n*(t+3), t+3):
        lo, hi = 1-j, b+j
        for x, y in square(b, j)-square(b, j-1):
            if x in (lo, hi):
                v = (1 if x == hi else -1, 0)
            else:
                v = (0, 1 if y == hi else -1)
            count += 1
            p = (x, y)
            for l in range(t+1):
                assert max(1-p[0], p[0]-b, 1-p[1], p[1]-b) == j+l
                assert p not in touched
                touched.add(p)
                p = add(p, v)
    assert count == 4*n*(b+5+(n-1)*(t+3))


for args in product((1, 2, 6, 12), (1, 3, 7), (1, 2, 5)):
    rays(*args)

assert 6 - Q(3, 4)*2 == 9*(Q(1, 4)*2)
assert 6 - 2 == 16*Q(1, 4)
b, t, n = 1000, 48, 206
h = n*(t+3)
m = 4*n*(b+5+(n-1)*(t+3))
assert h == 10506 and 17**n > 12*(b+2*h)*16**n
assert Q(m, 2**t) < Q(4, 10**8)
print("PASS disjoint rays and growth, side through", b, "collar", h, "loss below 4e-8")
