"""Straight color-changing strip inequalities, exchange one."""
from itertools import combinations, combinations_with_replacement
import subprocess
import sys
import numpy as np
from scipy.linalg import cholesky

D = 3000000
PRICES = [
    -1554, -4586, 7766, 13274, -13048, 2909, -4808, -3299, -7376, 5380,
    696, -800, 5753, -3325, -10423, 16895, -311, 6481, 866, 6852,
    -7145, 3142, 2841, -14458, -3875, -5533, -5159, 2692, -73, 14544,
    -5179, 4167, -176, -3191, -6353, -263, -5386, 6636, 356, 2410,
    -1143, -4919, 23196, -6777, 9878, -4277, -2824, -3302, -7410, 2932,
    4920, 1115, -302, -12391, 5575, -3021, -3849, -189, -2213, 7328,
    -4939, 10104, 2095, -734, 1195, -5059, -215, 8001, -16960, 10152,
    -155, -10230, 3016, -14729, 2936, 16851, 7733, -7299,
]


def patch(width):
    def move(p):
        i, t = p
        return (7-i, t+i-3) if width == 4 else (i, t+1)

    faces = []
    starts = [2, 2, 0, 1] if width == 4 else [0]*4
    repeat = 3 if width == 4 else 2
    for j, start in enumerate(starts):
        i = 1+j//2
        face = [(i, 0), (i+1, -(j % 2)), (i+2, -1)]
        for k in range(start+repeat):
            if k >= start:
                edges = [e for e in combinations(sorted(face), 2)
                         if (e[0][0], e[1][0]) not in
                         [(1, 2), (width+1, width+2)]]
                faces.append(edges)
            face = [move(p) for p in face]
    slots = sorted(set(e for f in faces for e in f))
    loc = {e: i for i, e in enumerate(slots)}
    fs = [[loc[e] for e in f] for f in faces]
    prices = []
    if width == 4:
        shift = {}
        for e, a in loc.items():
            d = tuple(sorted(map(move, e)))
            if d in loc:
                shift[a] = loc[d]
        keys = list(combinations_with_replacement(shift, 2))
        assert len(keys) == len(PRICES) == 78 and max(map(abs, PRICES)) < 25000
        for (a, b), v in zip(keys, PRICES):
            prices.extend([(a, b, 3*v), (shift[a], shift[b], -3*v)])
    m = len(slots)
    assert m == (17 if width == 4 else 9)
    return m, fs, prices, repeat


def matrix(width, q):
    m, faces, prices, repeat = patch(width)
    words = np.array([s for s in range(1 << m) if s.bit_count() == q], dtype=np.int32)
    n = len(words)
    B = np.zeros((n, n), dtype=np.int32)
    def add(a, b, v):
        if a == b:
            B.flat[::n+1] += v*((words >> a) & 1)
        else:
            ix = np.nonzero(((words >> a) ^ (words >> b)) & 1)[0]
            iy = np.searchsorted(words, words[ix] ^ (1 << a) ^ (1 << b))
            B[ix, iy] += v
    for face in faces:
        count = sum((words >> a) & 1 for a in face)
        B.flat[::n+1] += (D//(200*repeat))*(100*count**2-13*count)
        for a, b in combinations(face, 2):
            add(a, b, D//(2*repeat))
    for a, b, v in prices:
        add(a, b, v)
    # 4 distinct triangle orbits, each allotted 1/6 reference particles.
    # In the last test demand positivity even without the constant.
    if q < (5 if width == 4 else 3):
        B.flat[::n+1] += 260000 - (4500 if width == 4 else 30000)
    return B


def check(binary, B):
    # The binary independently verifies positivity. Cholesky only proposes G.
    n = len(B)
    A = B.astype(float, order="F")
    A /= D
    A.flat[::n+1] -= 0.00005
    F = cholesky(A, lower=True, overwrite_a=True)
    F *= 300000000
    np.rint(F, out=F)
    assert np.max(np.abs(F)) < 2**30
    G = F.astype(np.int32, order="C")
    del F, A
    with subprocess.Popen([binary], stdin=subprocess.PIPE) as proc:
        proc.stdin.write(f"{n}\n".encode("ascii"))
        proc.stdin.write(memoryview(B).cast("B"))
        proc.stdin.write(memoryview(G).cast("B"))
        proc.stdin.close()
        if proc.wait():
            raise ArithmeticError("Integer residual check failed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for width, last in [(2, 3), (4, 5)]:
        for q in range(1, last+1):
            B = matrix(width, q)
            check(sys.argv[1], B)
            print("PASS width", width, "occupation", q, "order", len(B), flush=True)
            del B
