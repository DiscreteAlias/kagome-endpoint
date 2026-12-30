"""Check the adjacent-face comparison and numerical energy fractions exactly."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions")


def twice(face, words):
    """Diagonal q^2 and unit entries for an exchange of unlike spins."""
    mask = sum(1 << i for i in face)

    def entry(x, y):
        if x == y:
            return (x & mask).bit_count() ** 2
        return int((x ^ y) & ~mask == 0 and (x ^ y).bit_count() == 2)

    return [[entry(x, y) for y in words] for x in words]


def psd(matrix):
    a = [list(map(F, row)) for row in matrix]
    assert a == list(map(list, zip(*a)))
    while a:
        p = a[0][0]
        if p < 0 or (p == 0 and any(a[0])):
            return False
        a = [[v - row[0] * a[0][j] / p if p else v
              for j, v in enumerate(row[1:], 1)] for row in a[1:]]
    return True


def pair(k, q):
    words = [x for x in range(32) if x.bit_count() == q]
    a, b = (twice(face, words) for face in [(0, 1, 2), (0, 3, 4)])
    r = range(len(words))
    assert psd(a) and psd(b)
    return psd([[1000 * sum(a[i][l] * b[l][j] + b[i][l] * a[l][j] for l in r)
                 + 2 * k * (a[i][j] + b[i][j]) for j in r] for i in r])


def check():
    assert sum(sum(x.bit_count() == q for x in range(32)) for q in range(6)) == 32
    assert all(pair(867, q) for q in range(6))
    assert not pair(866, 2)
    print("PASS shared spin, 6 number sectors, 867/1000 works, 866/1000 fails")
    c = F(867, 1000)
    mu = F(1261, 10000)
    flat = 1 - (mu + 2 * c / 64) / F(1, 5)
    assert flat == F(7489, 32000) and flat > F(234, 1000)
    x = F(22, 7) / 64
    assert 1 - x*x/8 > 0
    ratio = (16*x / (1 - x*x/8))**2
    tapered = 1 - ratio * (mu + c*x*x) / mu
    assert tapered > F(372, 1000)
    print("PASS retained local energy, flat", flat, "sine >", tapered)


if __name__ == "__main__":
    check()
