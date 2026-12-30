"""Rational arithmetic and independent finite droplet geometry checks."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import factorial


def trigonometry():
    def series(x, parity, n):
        return sum((-1)**j * x**(2*j+parity) / factorial(2*j+parity)
                   for j in range(n+1))

    def atan_low(x):
        return sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(8))

    pi_low = F('3.14')
    # atan(1/2) + atan(1/3) = pi/4. Alternating series bound.
    assert 4*(atan_low(F(1, 2)) + atan_low(F(1, 3))) > pi_low
    mu, k = F('.1265'), F('.427')
    x = F('.8')
    assert mu-k + k*series(F('.78'), 0, 5) > 0
    assert -F('.004') < mu-k + k*series(x, 0, 5)
    assert mu-k + k*series(x, 0, 4) < 0
    assert series(x, 1, 4) < F('.71736')
    upper = (x*(mu-k) + k*F('.71736') + F('.004')*F('.02')) / pi_low
    assert upper < mu/6-F('.00005')
    assert k-mu+upper < F('.322')
    assert F('.322')+F('.00005')+mu/3 < F('.365')
    for count, value in enumerate([k, F('.27')], start=1):
        assert F('.373')/(F('.373')+F(count, 2)) >= value
    print("PASS free crossing spins, rational estimates")


# All sites and faces below are in (s,r) coordinates.
STEPS = [(1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1)]


def patch(n, j0):
    result = set()
    for s in range(j0, 3*n-1, 3):
        for r in range(j0, 3*n-1, 3):
            neighbors = [(s+u, r+v) for u, v in STEPS]
            for i in range(6):
                face = tuple(sorted(((s, r), neighbors[i-1], neighbors[i])))
                assert face not in result
                result.add(face)
    return result


def sample(n, k):
    # Core centers end at 3n-5, one step before 3n-2.
    removed = patch(n, 3)
    core = patch(n-1, k)
    assert core <= removed
    wall = removed - core
    wide = k == 7
    assert len(wall) == (24*n-48 if wide else 12*n-18)
    edges = Counter(e for face in wall for e in combinations(face, 2))
    assert set(edges.values()) == {1, 2}
    assert list(edges.values()).count(1) == (16*n-36 if wide else 16*n-28)
    load = Counter()

    def face(i, sign, t, width, reflected, exchanged, power, weight):
        # Start in (s,t), then move to the selected side of the square.
        seed = [(i, 0), (i+1, -sign), (i+2, -1)]
        for _ in range(power):
            seed = [(7-s, h+s-3) for s, h in seed]
        physical = []
        for s, h in seed:
            r = s+3*(h+t)
            if reflected:
                s, r = 3*n-s, 3*n-r
            if exchanged:
                s, r = r, s
            physical.append((s, r))
        f = tuple(sorted(physical))
        assert f in wall
        load[f] += weight
        for a, b in combinations(range(3), 2):
            crossing = tuple(sorted([seed[a][0], seed[b][0]])) in [
                (1, 2), (width+1, width+2)]
            e = tuple(sorted([physical[a], physical[b]]))
            assert edges[e] == (1 if crossing else 2)

    # Units of 1/6, so every face has capacity six.
    for t in range(2, n-4):
        for exchanged in (False, True):
            for j in range(4):
                i, sign = 1+j//2, j % 2
                if wide:
                    first = (2, 2, 0, 1)[j]
                    for shift in range(2):
                        for a in range(first, first+3):
                            face(i, sign, t, 4, False, exchanged, a+shift, 2)
                        face(i, sign, t+shift, 2, True, exchanged, 0, 3)
                else:
                    if i == 1:
                        face(i, sign, t, 1, False, exchanged, 0, 6)
                    face(i, sign, t, 2, True, exchanged, 0, 6)
    assert max(load.values()) <= 6
    assert len(wall)*6-sum(load.values()) == 6*(96 if wide else 54)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    trigonometry()
    for size in (7, 8, 9, 13, 26, 37):
        for start in (4, 7):
            sample(size, start)
    print("PASS 12 sample droplets, crossing edges and face weights")
