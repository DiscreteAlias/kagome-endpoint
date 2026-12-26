"""Independent exact finite checks for the rate argument. Requires Python 3.10+."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions")

# Kagome spins are triangular-lattice edges pointing E, S, NW.
D = ((1,0),(0,-1),(-1,1))


def sides(f):
    x,y,u = f
    if u:
        return ((x,y,0),(x+1,y,2),(x,y+1,1))
    return ((x,y,0),(x+1,y,1),(x+1,y-1,2))


def incident(e):
    x,y,d = e
    return (((x,y,1),(x,y,0)),((x,y-1,1),(x-1,y,0)),
            ((x-1,y,1),(x-1,y+1,0)))[d]


def ring(z):
    x,y = z
    return {(x,y,d) for d in range(3)} | {(x-a,y-b,d) for d,(a,b) in enumerate(D)}


def shift(z,a,b,M):
    return ((z[0]+a)%M,(z[1]+b)%M,*z[2:])


def hue(z):
    return (z[0]-z[1])%3


def chart(w,c):
    box = {(x+c,y) for x,y in product(range(w),repeat=2)}
    C = {z for z in box if hue(z) == 0}
    S = set().union(*(ring(z) for z in C))
    for x,y in box:
        for d in range(3):
            e = x,y,d
            if all(any(p[:2] in C for p in sides(f)) for f in incident(e)):
                S.add(e)
    faces = {f for e in S for f in incident(e)}
    assert len(C) == w*w//3 and len(S) <= 9*len(C) and len(faces) == 6*len(C)
    return C,S,faces


def grid(z,b,w):
    return any(min((a-h)%w,(h-a)%w) <= 4 for a,h in zip(z,b))


def seam_test():
    collisions = arrays = 0
    for w,c in product((3,6,9,12,15),range(3)):
        C,S,faces = chart(w,c)
        exterior = {e for f in faces for e in sides(f)} - S
        collisions += len(exterior)-len({shift(e,0,0,w) for e in exterior})
        for t,strip in ((1,0),(2,0),(3,0),(3,3),(3,6)):
            M = t*w + strip
            for b in ((0,0),(M-1,M-2),(2,M-1)):
                arrays += 1
                chosen = (hue(b)-c)%3
                used, centres, hit = set(),set(),set()
                for i,j in product(range(t),repeat=2):
                    def image(A):
                        return {shift(z,b[0]-c+i*w,b[1]+j*w,M) for z in A}
                    U,B,H = image(S),image(C),image(faces)
                    assert (len(U),len(B),len(H)) == (len(S),len(C),len(faces))
                    assert not (U & used or B & centres or H & hit or U & image(exterior))
                    assert {shift(f,0,0,M) for e in U for f in incident(e)} == H
                    assert all(hue(z) == chosen for z in B)
                    used |= U
                    centres |= B
                    hit |= H
                for z in product(range(M),repeat=2):
                    if hue(z) == chosen and z not in centres:
                        assert not hit & {shift(f,0,0,M) for e in ring(z) for f in incident(e)}
                    if not strip:
                        for d in range(3):
                            if chosen in (hue(z),hue(shift(z,*D[d],M))) or not grid(z,b,w):
                                assert (*z,d) in used
    assert collisions > 0
    raw = set(product(range(3), range(3), range(3)))
    bad = {f for e in raw for f in incident(e)}
    assert len(bad) > len({shift(f,0,0,3) for f in bad})
    print(f"Seams: {arrays} arrays, {collisions} exterior aliases, unguarded control detected")


def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]


def price(wave,M):
    """Gaussian integer amplitudes. Return mass, field plus hopping, density."""
    active = set().union(*wave)
    fixed = set.intersection(*(set(s) for s in wave))
    bonds = set()
    for e in active:
        for f in incident(e):
            for p in sides(f):
                j = shift(p,0,0,M)
                if e < j and j in active:
                    bonds.add((e,j))
    Z = H = P = hops = 0
    for w,amp in wave.items():
        prob = dot(amp,amp)
        Z += prob
        H += prob*len(w)
        for a,b in bonds:
            if a in w and b in w:
                P += prob
            elif a not in fixed and b not in fixed and ((a in w) != (b in w)):
                hops += dot(amp,wave.get(w ^ {a,b},(0,0)))
    return Z,F(2*H+hops,2*Z),F(P,Z)


def slice_test():
    # A selected branch at M=48, excess 1, slice on one wrapped cell.
    M,w,b = 48,12,(42,42)
    C,S,_ = chart(w,0)
    X = {shift(e,*b,M) for e in S}
    centres = {z for z in product(range(M),repeat=2) if hue(z) == 0}
    x,y = (0,0),(12,0)
    base = {(i,j,0) for i,j in centres-{x,y,b}} | {(41,42,0)}
    moving = sides((*x,1)) + sides((*y,1))
    wave = {frozenset(base.union(s)): (i%7-3,i%5+1)
            for i,s in enumerate(combinations(moving,3))}
    G = [z for z in product(range(M),repeat=2) if grid(z,b,w)]
    for s in wave:
        assert len(s) == M*M//3 + 1
        occ = defaultdict(list)
        for e in s:
            u,v = e[:2],shift(e[:2],*D[e[2]],M)
            occ[u].append({hue(u),hue(v)})
            occ[v].append({hue(u),hue(v)})
        passing = [a for a in range(3) if all(
            all(a in h for h in occ[z]) and (hue(z) != a or len(occ[z]) == 1) for z in G)]
        assert passing == [0]
    left,right = defaultdict(dict),defaultdict(dict)
    for s,amp in wave.items():
        left[s-X][s & X] = right[s & X][s-X] = amp
    Z,H,P = price(wave,M)
    assert H != M*M//3+1 and P > 0
    assert {len(s & X)-len(C) for s in wave} == {-1,0,1,2}
    sums,costs = [0,0],[]
    for s,amp in wave.items():
        a,d = left[s-X],right[s & X]
        assert {len(u)+len(v) for u in a for v in d} == {M*M//3+1}
        _,h,p = price(a,M)
        _,k,q = price(d,M)
        sums[0] += dot(amp,amp)*(h+k)
        sums[1] += dot(amp,amp)*(p+q)
        costs.append(h+k+p+q)
    assert sums == [Z*H,Z*P] and min(costs) < H+P < max(costs)
    assert min(map(len,right)) + min(map(len,left)) < M*M//3+1
    i,j = moving[:2]
    pair = {frozenset([i]):(1,0),frozenset([j]):(-1,0)}
    assert price(pair,M)[1] == F(1,2)
    assert price({frozenset([i]):(1,0)},M)[1] == 1
    mode = {frozenset([shift(e,0,0,M)]): (1 if e[:2] == x else -1,0) for e in ring(x)}
    assert price(mode,M) == (6,0,0)
    print(f"Slices: {len(wave)} configurations, k={M*M//3+1}, mean={H}+Delta*{P}, controls detected")


def arithmetic_test():
    checked = 0
    cases = ((27,1,*([0]*7)),(4,)*9)
    for group in (product(range(28),repeat=4),cases):
        for nums in group:
            m = sum(nums)-3*len(nums)
            if m <= 0:
                continue
            t = isqrt(9*m-1)+1
            L = 3*t + 3*((m-1)%t)
            assert 3*(L//(3*t)) == 3
            chosen,charge = [],0
            for k in nums:
                if k > 3:
                    chosen.append(k)
                    charge += k-3
                    if charge >= m:
                        break
            holes = charge-m
            assert len(chosen) <= m and 0 <= holes < 24 <= (t*t-len(chosen))*3
            q = L*L//3
            assert sum(chosen)+q-len(chosen)*3-holes == q+m
            if nums == cases[0]:
                assert holes == 23
            if nums == cases[1]:
                assert len(chosen) == len(nums)
            checked += 1
    print(f"Packing: {checked} positive-excess lists, maximal overshoot and duplicates included")

    def tail_ok(M):
        n = M//128
        return M*M*162**n <= 163**n
    k = 4296
    assert (128*(k+2)-1)**2*162 < (128*(k+1)-1)**2*163
    assert not tail_ok(128*k-3) and tail_ok(128*(k+1)-1)
    A = 60*2**97 + 432
    C = 1+48*(54+274*A)
    assert C == 125041055206512548163634804183972897
    print(f"Tail: last failing compatible side={128*k-3}; C >= {C}; size premise forces L >= {24*A}")


if __name__ == "__main__":
    seam_test()
    slice_test()
    arithmetic_test()
