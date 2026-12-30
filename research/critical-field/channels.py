"""Exact local checks for collective channels at the Heisenberg point."""
from itertools import combinations

import numpy as np
from scipy.linalg import cholesky
from scipy.sparse import csr_matrix


def star(n):
    masks = [z for z in range(4096) if z.bit_count() == n]
    loc = {z: i for i, z in enumerate(masks)}
    A = np.zeros((len(masks), len(masks)), dtype=np.int64)
    for i, z in enumerate(masks):
        for j in range(6):
            face = [1 << j, 1 << ((j + 1) % 6), 64 << j]
            A[i, i] += (z & sum(face)).bit_count() ** 2
            for a, b in combinations(face, 2):
                if bool(z & a) != bool(z & b):
                    A[i, loc[z ^ a ^ b]] += 1
    r = np.array([(z & 63).bit_count() for z in masks], dtype=np.int64)
    return A, r, [z >> 6 for z in masks]


def positive(B):
    # B / 1000 is the doubled local inequality. Only the proposal uses floats.
    assert len(B) <= 924 and B.dtype == np.int64
    assert np.array_equal(B, B.T) and -200000 < B.min() <= B.max() < 200000
    F = cholesky(B / 1000 - 0.0001 * np.eye(len(B)), lower=True)
    scale = 64000000
    X = np.rint(scale * F)
    assert (abs(X) < 2**31).all()
    G = X.astype(np.int64)
    assert all(sum(x * x for x in row) < 2**61 for row in G.tolist())
    # Cauchy bounds every partial dot product by 2^61. The first term is <2^60.
    T = csr_matrix(G)
    R = (scale**2 // 1000) * B - (T @ T.T).toarray()
    assert -(2**50) < R.min() <= R.max() < 2**50
    assert (2 * R.diagonal() > abs(R).sum(axis=1)).all()


def main():
    if not __debug__:
        raise RuntimeError("Use Python assertions")
    for n in range(2, 7):
        A, r, bridges = star(n)
        D = n + r - 2
        for j, mu in ((0, 185), (1, 380)):
            B = 1000 * A - np.diag(mu * D)
            B[(r[:, None] <= j) != (r[None, :] <= j)] = 0
            positive(B)
        for j, mu, price in ((0, 155, 3350), (1, 260, 850), (2, 285, 2450)):
            positive(1000 * A + np.diag(2 * price * (r == j) - mu * D))
        for mask, mu, price in ((3, 144, 6000), (5, 144, 6000),
                                (9, 144, 6000), (9, 160, 2150),
                                (21, 136, 12000)):
            off = np.array([(b & ~mask).bit_count() for b in bridges],
                           dtype=np.int64)
            positive(1000 * A + np.diag(price * off - mu * D))
        print("PASS channels, occupancy", n, "order", len(A), "10 checks")


if __name__ == "__main__":
    main()
