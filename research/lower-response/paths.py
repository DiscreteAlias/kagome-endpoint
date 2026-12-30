"""Small exact checks of the path construction and the two local weights."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

if not __debug__:
    raise RuntimeError('Use Python assertions')


def check_strip():
    # Each B spin must choose an AB edge. Exterior A sites already have
    # one particle apiece. Here S has two columns and four rows.
    S = list(product(range(2),range(-1,3)))
    targets = [(1,0),(1,1)]
    for z in targets:
        counts = Counter()
        for s in range(-1,3):
            for word in product(range(3),repeat=len(S)):
                incoming = [((0,s),1)]
                for (i,j),c in zip(S,word):
                    incoming.append(((i+(c!=0),j-(c==2)),c))
                mult = Counter(p for p,_ in incoming)
                if mult != Counter(S+[z]):
                    continue
                pair = tuple(sorted(c for p,c in incoming if p==z))
                counts[s,pair] += 1
        assert counts==Counter({(z[1],(0,1)):1,(z[1]+1,(0,2)):1})
    print('PASS direct AB enumeration, two columns')


def check_phase():
    # Use powers of eta=exp(i*pi/3) in the integer basis (1,eta).
    powers = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    for steps in range(1,13):
        for j in (-3,0,2):
            acc = [[0,0],[0,0]]
            for path in product((0,1),repeat=steps):
                s = j+sum(path)
                for k,v in enumerate(powers[2*s%6]):
                    acc[path[-1]][k] += v
            assert [tuple(a) for a in acc] == [
                powers[(2*j+steps-1+2*g)%6] for g in (0,1)]
    print('PASS complex path amplitudes, 1..12 steps')


def weight(rings):
    # A B-ring has one move onto the A ring, two to its bridges and
    # three to its exterior. Different exterior patterns are orthogonal.
    by_exterior = Counter()
    for w in product(range(6),repeat=rings):
        if any(j in (1,2) for j in w) or w.count(0)!=1:
            continue
        by_exterior[tuple(j if j>=3 else -1 for j in w)] += 1
    assert max(by_exterior.values()) == 1
    return Q(sum(c*c for c in by_exterior.values()),6**(rings+1))


if __name__ == '__main__':
    check_strip()
    check_phase()
    assert weight(3) == Q(1,48) and weight(2) == Q(1,36)
    assert weight(2)/(2*(1-weight(3))) == Q(2,141)
    print('PASS unmarked probability 1/48 and crossing factor 1/36')
