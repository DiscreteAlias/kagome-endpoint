"""Three-mark simultaneous return after pricing the entire next opening."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import isqrt

import numpy as np
from scipy import sparse as sp, linalg as la
from scipy.sparse.linalg import splu

from contact_star import (D, F, N, R, U, Z, build, checked, maxabs, prot,
                          pullback, sq, sub)
from continuum import positive
from direct import form
from rings import V1

if not __debug__:
    raise RuntimeError("Enable assertions")
assert N == 10**10 and U == 10**6
PRICE = 141900


def direct():
    # Actor star with allowed internal sides indicated by z.
    for z in (0, 1, 3, 5, 9):
        for n in range(5):
            A, B = form(z, n)
            if n == 1:
                # The marks exclude this reference when no bridge is occupied.
                A[:6, :6] += np.outer(V1[:, 0], V1[:, 0])
            bits = [m for m in range(64 * 64)
                    if m.bit_count() == n and (m >> 6) & ~z == 0]
            G = np.zeros_like(A)
            for h in range(6):
                if z >> h & 1:
                    continue
                # J*J for the lowering on side h, plus the reference output.
                J = np.zeros_like(A)
                v = np.zeros(len(A), dtype=np.int64)
                pair = (1 << h, 1 << ((h + 1) % 6))
                for k, m in enumerate(bits):
                    count = (m & sum(pair)).bit_count()
                    J[k, k] = count
                    if count == 1:
                        J[k, bits.index(m ^ sum(pair))] = 1
                    if n == 2 and m < 64:
                        for u in pair:
                            if m & u:
                                v[k] += V1[(m ^ u).bit_length() - 1, 0]
                G += 6 * (3, 3, 2, 2, 1)[n] * J + np.outer(v, v)
            # G bounds 24 times the actor's opening price.
            # H_star - .24 G/24 >= .084 d + .023 on marked actors.
            positive(500 * A - 42 * B - 10 * G - 23 * np.eye(len(A), dtype=np.int64))
    print("PASS direct star with fourth opening, floor .153 on triples", flush=True)


@lru_cache(None)
def opening(z, occupied, leaves):
    # Rows of A are actor labels in contact_star.cpp order, columns are masks.
    A = np.eye(64, dtype=np.int64)
    r = [1 << j for j in range(6)]
    A[r] = 0
    A[0] = 0
    A[1, 0] = 1
    A[np.ix_([0] + r[1:], r)] = V1.T
    G = np.zeros_like(A)
    for h in range(6):
        if z >> h & 1:
            continue
        J = np.zeros_like(A)
        for u in (1 << h, 1 << ((h + 1) % 6)):
            i = np.array([l for l in range(64) if l & u])
            J[:, i ^ u] += A[:, i]
        G += 6 * (1 + leaves) * (J @ J.T)
        if not occupied:
            q = J @ A[0]
            G += np.outer(q, q)
    return G, (A * A).sum(axis=1)


def gram(w, d):
    rows, cols, values = [], [], []
    for i in range(3):
        z = sum(1 << D.index(t) for j in range(3)
                if i != j and (t := sub(w[0, j, :2], w[0, i, :2])) in D)
        spectator = np.delete(w[:, :, 2:], i, axis=1)
        buckets = {}
        for m, r in enumerate(spectator):
            buckets.setdefault(tuple(r.flat), []).append(m)
        for t, ix in buckets.items():
            leaves = sum(t[j] == 0 and int(t[j+1]).bit_count() == 1 for j in (0, 2))
            assert np.all(w[ix, i, 3] == w[ix[0], i, 3])
            G, weights = opening(z, bool(w[ix[0], i, 3]), leaves)
            labs = w[ix, i, 2]
            assert len(set(labs)) == len(ix)
            factor = d[ix[0]] // weights[labs[0]]
            assert np.array_equal(d[ix], factor * weights[labs])
            r, c = np.nonzero(G[np.ix_(labs, labs)])
            ix = np.asarray(ix)
            rows.extend(ix[r])
            cols.extend(ix[c])
            values.extend(factor * G[labs[r], labs[c]])
    return sp.csr_matrix((values, (rows, cols)), shape=(len(w), len(w)))


def triple(X):
    parents = list(combinations(sorted(X), 2))
    H, d, w, p = build(parents + [tuple(sorted(X))])
    k = p.pop()[0]
    C = H[k:, :k]
    if (8, 0) in X:
        assert C[:, p[0]].nnz == 0
    G = gram(w[k:], d[k:])
    T = (500 * H[k:, k:] - sp.diags(150 * d[k:], dtype=np.int64) - 10 * G).tocsc()
    assert T.dtype == np.int64 and (T - T.T).nnz == 0
    assert k <= 768 and len(w) - k <= 5200
    lu = splu(T.astype(float), permc_spec='MMD_AT_PLUS_A', diag_pivot_thresh=0)
    Y = np.zeros(C.shape, dtype=np.int64)
    ids = np.unique(C.nonzero()[1])
    for i in range(0, len(ids), 24):
        j = ids[i:i+24]
        Y[:, j] = np.rint(lu.solve(C[:, j].toarray().astype(float)) * (500 * N)).astype(np.int64)
    del lu
    ymax = maxabs(Y)
    assert ymax < 2**44
    assert int(abs(T).sum(axis=1).max()) * ymax < 2**61
    assert int(abs(C).sum(axis=0).max()) * ymax < 2**61
    residual = 500 * N * C.toarray() - T @ Y
    sy, sr = sq(Y), sq(residual)
    # T/500 >= .006 I by direct(), hence inverse norm <= 167.
    margin = (isqrt(sy * sr) + 1) // (500 * N) + 1 + (167 * sr) // (250000 * N) + 1
    assert 0 < margin < 10**9
    raw = C.T @ Y
    J = (raw + raw.T + 1) // 2
    J[np.diag_indices_from(J)] += margin + k
    print("triple", X, "order", len(Y), "ports", k, "error units", margin, flush=True)
    return parents, H[:k, :k].toarray(), J, p, w[:k], d[:k]


def charges(X):
    parents, H, J, p, w, d = triple(X)
    assert maxabs(J) < 2**52
    K = J / (N * np.sqrt(np.outer(d, d)))
    blocks = [K[np.ix_(q, q)].copy() for q in p]
    weights = []
    for q in p:
        M = H[np.ix_(q, q)] / np.sqrt(np.outer(d[q], d[q]))
        weights.append(la.inv(M - np.eye(len(q))) * (.6 if len(q) == 190 else 1))
    for i, j in combinations(range(3), 2):
        L, R0 = weights[i], weights[j]
        u, s, v = la.svd(L @ K[np.ix_(p[i], p[j])] @ R0, full_matrices=False)
        x = la.solve(L, u, assume_a='pos')
        y = la.solve(R0, v.T, assume_a='pos')
        blocks[i] += (x * s) @ x.T
        blocks[j] += (y * s) @ y.T
    out = []
    for q, b in zip(p, blocks):
        E = np.rint((b + b.T) * (U/2) * np.sqrt(np.outer(d[q], d[q]))).astype(np.int64)
        E[np.diag_indices_from(E)] += 700
        assert maxabs(E) < 10**10
        out.append(E)
    checked(la.block_diag(*out) * (N // U) - J)
    return parents, H, out, p, w, d


def test():
    # Same rotations, multiplicities and endpoint checks as contact_star.test.
    pair = PRICE
    contact=[(Z,),((1,0),),(Z,(1,0)),(Z,(2,0))]
    H,d,w,p=build(contact)
    H=H.toarray()
    assert list(map(len,p))==[15,15,256,190] and np.all(d[:30]==36)
    A=H[:15,:15]
    coupling=H[:30,30:286]
    assert not np.any(H[:30,286:]) and not np.any(H[:15,15:30])
    assert np.array_equal(A,H[15:30,15:30])
    assert np.array_equal(w[:15,0,2],w[15:30,0,2])
    lanes=[(1,0),(2,0),(1,1),(5,0)]
    eff=[]; counts=[0]*4
    for g in range(4):
        q=p[2+int(g!=0)]
        eff.append(F*(U*H[np.ix_(q,q)]-2*pair*np.diag(d[q])))
    for t,z in enumerate([(0,1),(-1,1),(-1,0),(8,0)]):
        parents,B,out,b,v,e=charges((Z,(1,0),z))
        def debit(g,h,o,r,mult):
            src=b[r]
            dst=p[2+int(g!=0)]
            L=pullback(v[src],w[dst],h,o)
            def pull(P): return L.T@(P@L)
            assert np.array_equal(pull(B[np.ix_(src,src)]),144**2*H[np.ix_(dst,dst)])
            assert np.array_equal(pull(np.diag(e[src])),144**2*np.diag(d[dst]))
            Y=mult*pull(out[r])
            assert maxabs(Y)<2**57 and maxabs(eff[g])<2**60
            eff[g]-=Y
            counts[g]+=mult
        if t<3:
            for r,(i,j) in enumerate(parents):
                for o in range(2):
                    for h in range(6):
                        a=prot(sub(i,j) if o else sub(j,i),h)
                        if a in lanes: debit(lanes.index(a),h,o,r,[2,6,3][t])
        else:
            assert parents[0]==(Z,(1,0))
            for g in range(1,4):
                for o in range(2):
                    ref=lanes[g] if not o else sub(Z,lanes[g])
                    for h in range(6):
                        if sub(ref,D[h]) not in D:
                            debit(g,h,o,1,3)
                            debit(g,(h+3)%6,o,2,3)
    assert counts==[48,66,60,72]
    print('incident charges x6',counts)
    for g,G in enumerate(eff):
        checked(G)
        print('positive pair block',lanes[g])
    G=eff[0]
    K=coupling@la.solve(G.astype(float)/(F*U),coupling.T,assume_a='pos')
    u,s,v=la.svd(K[:15,15:])
    prices=[]
    for M in (K[:15,:15]+(u*s)@u.T,K[15:,15:]+(v.T*s)@v):
        P=np.rint((U/2)*(M+M.T)).astype(np.int64)
        P[np.diag_indices_from(P)]+=2000
        assert maxabs(P)<10**9
        prices.append(P)
    checked(np.block([[G,F*U*coupling.T],[F*U*coupling,F*la.block_diag(*prices)]]))
    labels=w[:15,0,2]
    X=U*A
    for h in range(3):
        rb=R[h][1]
        T=(rb[labels][:,None]==labels[None,:]).astype(np.int64)
        X-=T.T@(prices[0]+prices[1])@T
    checked(X - 2 * 36 * PRICE * np.eye(15, dtype=np.int64))
    print("PASS K3 >= .1419 (P1+P2) + .15 P3 + .24 C34* C34")


def bounds():
    a, b, c, e, t = map(Q, ('.1419', '.15', '.24', '.1261', '.1605'))
    assert a * U == PRICE
    u = 4 * c * (a - e + (b - e) * t)
    assert (t + u)/(1 + t + u) > Q('.1520')
    assert u/(1 + t + u) > Q('.01598')
    print("PASS limiting mass >15.20% above two marks and >1.598% above three")

    # Finite-energy tests, without the minimizing equation.
    alpha = Q('.184')
    beta = alpha / Q('.1745')
    s = Q('.9')
    A, B, C = (2*s - s*s) * a, (2*s - s*s) * b, s / (c * (2-s))
    assert 0 < A < B
    r = (e + C + (B+C) * e / beta) / (A + C + (B+C) * alpha / beta)
    r3 = (e + C + (B-A) * e / (alpha+beta)) / (A + C + (B-A) * alpha / (alpha+beta))
    assert 1-r > Q('.0502') and 1-r3 > Q('.00415')
    print("PASS at energy <= .1261 mass >5.02% above two marks and >.415% above three")


if __name__ == '__main__':
    direct()
    test()
    bounds()
