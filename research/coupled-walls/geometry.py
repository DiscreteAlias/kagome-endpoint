"""Check the physical edges, reset cuts and patch order on finite triangles."""
from collections import Counter
from itertools import combinations, product
from proof import geometry


def faces(center):
    s, r = center
    steps = ((2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2))
    neighbors = [(s+i, r+j) for i, j in steps]
    return {tuple(sorted([center, a, b])) for a, b in
            zip(neighbors, neighbors[1:]+neighbors[:1])}


def sample(n):
    def region(c):
        centers = [(s, r) for s in range(c, 3*n+1, 3) for r in range(c, 3*n+1, 3)
                   if 3*n-s-r >= c]
        return {f for p in centers for f in faces(p)}
    exterior_hole, core = region(0), region(7)
    assert core < exterior_hole
    active = exterior_hole - core
    assert len(active) == 42*(n-2)
    count = Counter(e for f in active for e in combinations(f, 2))
    assert set(count.values()) == {1, 2}

    load, parallel, bridges = Counter(), Counter(), Counter()
    for axis in range(3):
        def point(x, y):
            triple = (x, y, 3*n-x-y)
            return triple[-axis % 3], triple[(1-axis) % 3]

        previous = None
        for t in range(4, n-3):
            spins = {}
            for s in range(2):
                center = point(4*s, 3*t-2*s)
                arc = [(2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2)]
                if s:
                    arc = [(-x, x+y) for x, y in arc]
                neighbors = [point(4*s+x, 3*t-2*s+y) for x, y in arc]
                for j, corner in enumerate(neighbors):
                    spins[6*s+j] = tuple(sorted((center, corner)))
                for b in range(2):
                    for j, base in enumerate([12, 22, 18]):
                        x, y = (neighbors[(1-2*b)*i % 6] for i in (j, j+1))
                        e = tuple(sorted((x, y)))
                        spins[base+2*s+b] = e
                        if base == 22:
                            parallel[e] += 1
                            assert count[e] == 2
                        if base == 18:
                            bridges[e] += 1
                            assert count[e] == 1, (n,t,axis,s,b,e,center, count[e])
            for b in range(2):
                spins[16+b] = tuple(sorted((point(1, 3*t+1-3*b), point(3, 3*t-3*b))))
            assert len(set(spins.values())) == 26
            if previous is not None:
                assert previous[16] == spins[17]
                assert set(previous.values()) & set(spins.values()) == {
                    spins[17], spins[23], spins[25]}
            previous = spins
            for weight, f in geometry(22):
                sites = {spins[i] for i in f}
                triangle = tuple(sorted(set(p for e in sites for p in e)))
                assert len(triangle) == 3 and triangle in active
                other = set(combinations(triangle, 2)) - sites
                assert other <= {spins[i] for i in range(22, 26)}
                assert len(other) == (weight == 9600)
                assert all(count[spins[i]] == (1 if i >= 18 else 2) for i in f)
                load[triangle] += 1
    assert set(load.values()) == {1} and len(load) == 42*(n-7)
    assert set(bridges.values()) == {1} and len(bridges) == 12*(n-7)
    assert max(parallel.values()) <= 2 and len(parallel) == 6*(n-6)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for size in (8, 9, 12, 17, 40):
        sample(size)
    print("PASS five triangle sizes, spin labels, reset cuts and shared edges")
