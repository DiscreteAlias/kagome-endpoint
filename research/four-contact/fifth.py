"""Necessary tail weight for unrestricted pairs, with the fifth opening."""
from fractions import Fraction as Q

import numpy as np
from scipy.linalg import block_diag

from spectators import base, block, enumeration, modes, slot
from continuum import gram
from rings import lower, V1

if not __debug__:
    raise RuntimeError("Enable assertions")


def opening(root, leaves):
    """Raw upper form for 24 times the actor's outward transition Gram."""
    n, k, F, G = root
    pieces = []
    for b in range(64):
        z = n-b.bit_count()
        other = k+(b & ~F).bit_count()
        if z < 0 or z > 6 or other >= 4:
            continue
        W = modes(z, b != 0)
        A = np.zeros((W.shape[1], W.shape[1]), dtype=np.int64)
        if other == 3 and z > 0:
            count = leaves[slot(n, k, F, G, b, 1)]
            assert 0 <= count <= 3
            for h in range(6):
                if (b | F) >> h & 1:
                    continue
                J = lower(z, h) @ W
                if z == 1 and b:
                    assert not J[:, 0].any()
                A += 6*(1+count)*(J.T @ J)
                if b == 0 and z == 2:
                    v = J.T @ V1[:, 0]
                    A += np.outer(v, v)
        pieces.append(A)
    return block_diag(*pieces)


def verify():
    unit = 10**6
    price = 6666
    g = Q('.2658')
    t = Q(12*price, unit)
    leaves = {}
    R, S, ix, rows = enumeration(leaves)
    assert (len(R), len(S), len(rows)) == (155, 972, 3906)
    x = np.loadtxt(base/'fifth.txt', dtype=np.int64)
    assert len(x) == len(S) and abs(x.astype(object)).max() < 20000000
    for root in R:
        H, d, j = block(root, ix)
        A = opening(root, leaves)
        assert A.shape == H.shape and abs(A).max() < 10000
        assert min(d) >= 1 and max(d) <= 12 and abs(H).max() < 10000
        gram(unit*H - price*A - np.diag((2*x[j]+1)*d))
    floors = [min(sum(int(x[j]) for j in row) for row in rows if len(row) == i)
              for i in range(1, 5)]
    print("PASS fifth opening, 155 stars, grade floors / 1e6", floors)
    assert min(floors) >= g*unit and t == Q('.079992')
    print("PASS K4 >= .2658 I + .079992 C45* C45 in charge two")

    e, s = Q('.2522'), Q('.95')
    a = (2*s-s*s)*g
    assert (a-e)/(a+s/(t*(2-s))) > Q('.001117')
    u = 4*t*(g-e)
    assert u/(1+u) > Q('.004332')
    print("PASS mass above four marks >0.1117% at energy <= .2522")
    print("PASS lower limit of mass above four marks >0.4332% at infimum <= .2522")


if __name__ == '__main__':
    verify()
