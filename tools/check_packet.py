#!/usr/bin/env python3
"""Independent integer check of the trial packets, triangle before mobile.

Run with Python 3.10+ and no dependencies. No project imports, packed tables,
or cached contractions. ShiftData.lean is read for comparison only after
contraction. Orthogonal spectator modes allow grouping the entire 12-spin
cluster (ring and all six adjacent bridges) before evaluating face Gram forms.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from gzip import open as gzopen
from itertools import combinations, product
from math import prod
from pathlib import Path
from struct import Struct
import re
import sys

if not __debug__:
    raise RuntimeError("Run without -O, assertions verify the results.")
base = Path(__file__).resolve().parents[1]
steps = ((1, 0), (0, 1), (-1, 1))
# Cartesian embedding (u,v) -> (u+v/2, sqrt(3)*v/2) in doubled lattice units.
rays = steps + tuple((-a, -b) for a, b in steps)


def geometry(L):
    """Test the full torus, including wrapping bonds, against Euclidean adjacency."""
    def p(u, v):
        return (u % (2 * L), v % (2 * L))

    sites = {p(u, v) for u, v in product(range(2 * L), repeat=2) if u % 2 or v % 2}
    nn = {frozenset((i, p(i[0]+a, i[1]+b))) for i in sites for a, b in steps
          if p(i[0]+a, i[1]+b) in sites}
    assert len(nn) == 6 * L * L
    rings, bridges, edges, count = set(), set(), [], defaultdict(int)
    for x, y in product(range(L), repeat=2):
        if (x-y) % 3:
            continue
        u, v = 2*x, 2*y
        ring = [p(u+a, v+b) for a, b in rays]
        assert not rings.intersection(ring)
        rings.update(ring)
        for s, (a, b) in enumerate(rays):
            c, d = rays[(s+1) % 6]
            q = p(u+a+c, v+b+d)
            if s < 3:
                # The other centre is the image of step s by (i-j,i+2j).
                i, j = steps[s]
                assert (i-j, i+2*j) == (a+c, b+d)
                assert q not in bridges
                bridges.add(q)
            tri = [ring[s], ring[(s+1) % 6], q]
            edges.extend(map(frozenset, combinations(tri, 2)))
            for t in tri:
                count[t] += 1
    assert rings.isdisjoint(bridges) and rings | bridges == sites
    assert len(edges) == len(nn) and set(edges) == nn and set(count.values()) == {2}


# Unnormalised ring eigenmodes, with the other spin sectors in the occupation basis.
basis = [{m: 1} for m in range(64)]
basis[1] = {0: 1}
for j, vector in {
    0: (1, -1, 1, -1, 1, -1), 2: (1, 1, 1, 1, 1, 1),
    4: (2, 1, -1, -2, -1, 1), 8: (0, 1, 1, 0, -1, -1),
    16: (2, -1, -1, 2, -1, -1), 32: (0, 1, -1, 0, 1, -1)
}.items():
    basis[j] = {1 << i: a for i, a in enumerate(vector) if a}


def dot(u, v):
    return sum(a * v.get(m, 0) for m, a in u.items())


weights = [dot(u, u) for u in basis]
assert min(weights) > 0 and all(not dot(u, v) for u, v in combinations(basis, 2))
particles = []
for u in basis:
    n, = set(mask.bit_count() for mask in u)
    particles.append(n)


@cache
def local(state):
    """Apply the three-site sum of spin-raising operators and pair projectors.

    Use all 12 spins, including the five other bridges on each face. Keep
    ring and bridge contributions separate so all five columns can be checked.
    """
    label, bridges = state % 64, state >> 6
    r, b, pp, pq = (defaultdict(int) for _ in range(4))
    for mask, a in basis[label].items():
        m = mask | bridges << 6
        for s in range(6):
            i, j, k = 1 << s, 1 << ((s+1) % 6), 1 << (s+6)
            for bit in (i, j):
                if m & bit:
                    r[s, m ^ bit] += a
                    if m & k:
                        pq[s, bit, m] += a
            if m & k:
                b[s, m ^ k] += a
            if m & i and m & j:
                pp[s, m] += a
    return r, b, pp, pq


@cache
def gram(u, v):
    r, b, pp, pq = local(u)
    R, B, PP, PQ = local(v)
    vector = (dot(r, R), dot(b, B), dot(r, B)+dot(b, R), 2*dot(pp, PP), 2*dot(pq, PQ))
    return vector if any(vector) else None


assert all(not any(v.values()) for v in local(0))  # no matrix elements at untouched centres
fmt = Struct('<bbHiB')


def two_rings():
    """Compare the 12-site Gram reduction to a direct spin-basis calculation."""
    # Two centres and one excess. The bridge bit is shared by both ends.
    terms = [(0,3,0,5),(0,5,0,7),(3,0,0,-11),(7,1,0,-2),
             (2,4,1,3),(4,2,1,-1),(4,4,1,-3),(1,3,1,13),(3,1,1,-5),
             (0,4,1,4),(2,0,1,-2)]
    psi = defaultdict(int)
    for j,k,b,w in terms:
        for m,z in basis[j].items():
            for n,t in basis[k].items():
                conf = m | n<<6 | b<<12
                assert conf.bit_count()==3
                psi[conf]+=w*z*t
    norm=sum(t*t for t in psi.values())
    assert norm > 0
    assert norm == sum(w*W*dot(basis[j],basis[J])*dot(basis[k],basis[K])
                       for (j,k,b,w),(J,K,B,W) in product(terms,repeat=2) if b==B)
    for s,(a,b) in enumerate(rays):
        c,d = rays[(s+1)%6]
        q = a+c,b+d
        sites = list(rays) + [(2*q[0]+x,2*q[1]+y) for x,y in rays]+[q]
        assert len(set(sites))==13
        bonds=[(1<<i,1<<j) for i,j in combinations(range(13),2)
               if (sites[i][0]-sites[j][0],sites[i][1]-sites[j][1]) in rays]
        assert len(bonds)==16
        h0,p=6*norm,0
        for m,w in psi.items():
            for i,j in bonds:
                if m&i and m&j:
                    p+=2*w*w
                elif m&(i|j):
                    h0+=w*psi.get(m^i^j,0)
        columns=[0]*5
        for (j,k,t,w),(J,K,T,W) in product(terms,repeat=2):
            for z,u,v,f in ((s,j,J,dot(basis[k],basis[K])),
                            ((s+3)%6,k,K,dot(basis[j],basis[J]))):
                block = gram(u | (t<<(6+z)),v | (T<<(6+z)))
                if block:
                    for i,e in enumerate(block):
                        columns[i]+=w*W*f*e
        assert sum(columns[:3]) == h0 and sum(columns[3:]) == p
        assert 2*h0>=p>=0
        print('PASS side',s, 'norm',norm,'twice cost coefficients',h0,p)


def groups(name):
    """Form exact keys for every active 12-site cluster in each row.

    Encoding as length-delimited bytes bounds memory. Hash only selects
    a partition. All spectator words in a partition are compared in full.
    """
    partitions = [bytearray() for _ in range(64)]
    seen, touched = set(), set()
    D = 0
    with gzopen(base / "data" / (name+".txt.gz")) as f:
        for line in f:
            c, *fields = map(int, line.split())
            assert 0 < abs(c) <= 10**6 and len(fields) % 3 == 0 and 3 <= len(fields) <= 24
            tokens = list(zip(fields[::3], fields[1::3], fields[2::3]))
            assert tokens == sorted(set(tokens)) and tokens[0][:2] == (0, 0)
            key = bytes(a+8 for a in fields)
            assert key not in seen
            seen.add(key)
            modes, flags, links = {}, defaultdict(int), []
            for x, y, j in tokens:
                assert 0 <= x <= 4 and abs(y) <= 4 and 1 <= j <= 66
                if j < 64:
                    assert (x, y) not in modes
                    modes[x, y] = j
                else:
                    a, b = steps[j-64]
                    flags[x, y] |= 1 << (j-64)
                    flags[x+a, y+b] |= 1 << (j-61)
                    links.append((x, y, x+a, y+b, j))
            assert len(modes) <= 5 and len(links)+sum(particles[j]-1 for j in modes.values()) == 1
            D += c*c * 6**(6-len(modes)) * prod(weights[j] for j in modes.values())
            active = modes.keys() | flags.keys()
            touched.update(active)
            for z in active:
                h, k = z
                ext = []
                for t, j in modes.items():
                    if t != z:
                        ext.extend((t[0]-h+16, t[1]-k+16, j))
                for x, y, u, v, j in links:
                    if (x, y) != z and (u, v) != z:
                        ext.extend((x-h+16, y-k+16, j))
                state = modes.get(z, 0) | flags.get(z, 0) << 6
                assert state != 0
                sig = bytes(ext)
                buf = partitions[hash(sig) % len(partitions)]
                buf.extend(fmt.pack(h, k, state, c, len(sig)))
                buf.extend(sig)
    return partitions, D, len(seen), [(x-y, x+2*y) for x, y in touched]


def contract(partitions):
    tab = defaultdict(lambda: [0]*5)
    for buf in partitions:
        groups = defaultdict(list)
        i = 0
        while i < len(buf):
            x, y, u, c, size = fmt.unpack_from(buf, i)
            i += fmt.size
            groups[bytes(buf[i:i+size])].append((x, y, u, c))
            i += size
        buf.clear()
        for ext, entries in groups.items():
            modes = [j for j in ext[2::3] if j < 64]
            factor = 6**(5-len(modes)) * prod(weights[j] for j in modes)
            for x, y, u, c in entries:
                for a, b, v, d in entries:
                    val = gram(u, v)
                    if val is None:
                        continue
                    t = tab[x-a, y-b]
                    f = factor*c*d
                    for col, z in enumerate(val):
                        t[col] += f*z
    return {k: tuple(v) for k, v in tab.items() if any(v)}


def expected(name):
    code = (base / 'Kagome/Certificate/ShiftData.lean').read_text()
    body = code.split("def "+name+" :", 1)[1].split("]", 1)[0]
    result = {}
    for line in body.splitlines():
        if '⟨' in line:
            x, y, *v = map(int, re.findall(r'-?\d+', line))
            assert (x, y) not in result and len(v) == 5
            result[x, y] = tuple(v)
    return result


def verify(name):
    print("Checking", name, flush=True)
    parts, D, rows, coords = groups(name)
    print("Rows, norm, sorted chart bounds", rows, D,
          [(min(a), max(a)) for a in zip(*coords)], flush=True)
    tab = contract(parts)
    assert tab == expected(name)
    assert all(tab[-x, -y] == v for (x, y), v in tab.items())
    h, p = sum(sum(v[:3]) for v in tab.values()), sum(sum(v[3:]) for v in tab.values())
    F = Fraction(h+p, 2*D)
    print(f"Matched {len(tab)} displacements. H={h}, P={p}, U(1)={F}")
    if name == "triangle":
        assert (rows, D, h, p, F) == (10026, 1166637505392, 294879902976, 88979020992,
                                        Fraction(444281162, 2700549781))
        tests = [(388, Fraction(1, 6), 1185)]
    else:
        assert (rows, D, h, p, F) == (600000, 46655963626839540, 9055099028791680,
                                        2839598983287344, Fraction(36264323207558, 284487583090485))
        tests = [(35, Fraction(3, 20), 126), (28208, Fraction(51, 400), 84645)]

    def price(k):
        n = sum(sum(v)*max(0, k-abs(x))*max(0, k-abs(y)) for (x, y), v in tab.items())
        return Fraction(n, 2*D*k*k)

    off = [(abs(x), abs(y), sum(v)) for (x, y), v in tab.items() if x or y]
    assert all(z < 0 for _, _, z in off)  # clipped relative overlaps increase, price decreases
    assert any(x+y == 1 for x, y, _ in off)
    for k, bound, L in tests:
        assert F < price(k) < bound <= price(k-1)
        assert (3*k+20+2)//3*3 == L
        print(f"k={k}, L={L}, strict slack={bound-price(k)}, previous excess={price(k-1)-bound}")
    print("PASS", name, flush=True)


if __name__ == "__main__":
    for length in (9, 12, 15, 18, 21, 24):
        geometry(length)
    print("PASS torus geometry and basis")
    two_rings()
    verify("triangle")
    if "--triangle-only" not in sys.argv:
        verify("mobile")
