"""Squared two-mark equation with the two-parent path contribution kept."""
from fractions import Fraction as Q
from itertools import combinations
import numpy as np
from scipy import linalg as la
from rings import modes, lower, single, pair
from opening import separated
from continuum import positive
from contact_star import checked

if not __debug__:
    raise RuntimeError("Enable assertions")

# Common scale and integer proposal precision.
N = 432 * 10**8
R_SCALE = 10**5

EYES = np.eye(15, dtype=np.int64)


def gram24(h):
    # As in lower-response/opening.py, in the actual orientation of a bond.
    blocks = []
    for m in range(2):
        for l in range(4 - m):
            def factors(z, direction):
                W = modes(z, m != 0)
                U = W.T @ W
                if m and z == 1:
                    U[0, 0] *= 2
                T = np.zeros_like(U)
                for j in range(6):
                    if j == direction or not z:
                        continue
                    J = lower(z, j) @ W
                    T += 6 * J.T @ J
                    if not m and z == 2:
                        v = J.T @ np.array([1, -1] * 3)
                        T += np.outer(v, v)
                return U, T

            a, b = factors(l, h)
            c, d = factors(3 - m - l, h + 3)
            blocks.append(np.kron(a, d) + np.kron(b, c))
    return la.block_diag(*blocks)


def path(h):
    # Columns in raw pair coordinates with mass 6*D. Rows indexed by
    # unordered pairs of outgoing directions at the left and right centers.
    M = np.zeros((30, 256), dtype=np.int64)
    directions = list(combinations(range(6), 2))
    W = modes(1, True)
    for role in range(2):
        j = h + 3 * role
        # 190 unbridged words, 15 bridged words with empty first ring,
        # then a 6-by-6 product with both rings singly occupied.
        cols = 205 + (1 if role else 6) * np.arange(6)
        for k in range(6):
            if k != j:
                row = 15 * role + directions.index(tuple(sorted([j, k])))
                sign = 1 if j < k else -1
                M[row, cols] = sign * 3 * (lower(1, k) @ W).ravel()
    return M


def square(B, D, G, factor, params):
    shift, gap, slope, tau = params
    # S/10^4 is the physical shifted form with mass D.
    S = 5000 * B - shift * np.diag(D)
    assert max(np.max(np.abs(A.astype(object))) for A in (B, G)) < 10**6
    bound = int(abs(S).max()) * int(abs(S * (144 // D)).sum(axis=1).max())
    assert factor * (3 * bound + (tau // 24) * int(abs(G).max())) < 2**61
    assert (144 % D == 0).all() and N == 3 * 144 * 10**8
    T = factor * (3 * ((S * (144 // D)) @ S) - (tau // 24) * G)
    if gap:
        T -= factor * (N // 10**8) * gap**2 * np.diag(D)
    return S, T


def edge(h, params):
    shift, gap, slope, tau = params
    B, D, ends = pair(3, h)
    C = np.column_stack(ends)
    S, T = square(B, D, gram24(h), 6, params)
    assert np.max(np.abs(C.astype(object))) < 20
    assert int(abs(S * (144 // D)).sum(axis=1).max()) < 10**10
    # Tangent to the singleton squared norm, with slope/25 times the input.
    V = (N // (2 * 10000 * 144)) * ((S * (144 // D)) @ C)
    V += (slope * N // 50) * C
    J = (N // (24 * 144)) * ((C.T * (144 // D)) @ C)
    return T, V, J, path(h)


def propose(edges, tau):
    # No correctness requirement on this feedback iteration.
    R = np.zeros((15, 15))
    for _ in range(6):
        tmp = np.zeros_like(R)
        for T, V, J, M in edges:
            C = V / N + (tau / N) * (M.T @ la.block_diag(R, R))
            U = la.solve(T / N, C, assume_a='pos')
            Z = C.T @ U - J / N
            u, _, v = la.svd(Z[:15, 15:])
            P = u @ v
            tmp -= M[:15] @ (U[:, :15] + U[:, 15:] @ P.T)
            tmp -= M[15:] @ (U[:, 15:] + U[:, :15] @ P)
        R = tmp
    return np.rint(R * R_SCALE).astype(np.int64)


def check(shift, gap, slope, t):
    assert shift in (920, 1261) and gap in (0, 920) and slope in (3, 4)
    tau = N * Q(t)
    assert tau.denominator == 1
    tau = int(tau)
    assert tau % 24 == 0 and tau < N
    params = shift, gap, slope, tau
    H, d, G = separated()
    _, T = square(H, d, G, 1, params)
    checked(T)
    edges = [edge(h, params) for h in range(3)]
    R = propose(edges, tau)
    assert np.max(np.abs(R.astype(object))) < R_SCALE and tau % R_SCALE == 0
    A, _ = single(2)
    X = (2 * slope * N // 250000) * (5000 * A - shift * EYES)
    X -= ((slope**2 * N // 625) + (gap**2 * N // 10**8)) * EYES
    for h, (T, V, J, M) in enumerate(edges):
        V += (tau // R_SCALE) * (M.T @ la.block_diag(R, R))
        Z = V.T @ la.solve(T / N, V / N, assume_a="pos") - J
        U, s, W = la.svd(Z[:15, 15:])
        blocks = [Z[:15, :15] + (U * s) @ U.T, Z[15:, 15:] + (W.T * s) @ W]
        prices = [np.rint((P + P.T) / 2).astype(np.int64) + 150000 * EYES for P in blocks]
        assert all(np.max(np.abs(P.astype(object))) < 2**47 for P in prices)
        checked(np.block([[T, V], [V.T, J + la.block_diag(*prices)]]))
        X -= prices[0] + prices[1]
        print("PASS squared equation, bond direction", h)
    positive(X.astype(object) * R_SCALE**2 - tau * (R.T.astype(object) @ R))
    print("PASS squared certificate", shift, gap, slope, t)


if __name__ == '__main__':
    check(1261, 0, 3, ".1605")
    check(920, 920, 4, ".1745")
