"""Dressed exterior and a three-mark core, in physical energy units."""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
import sys
import numpy as np

base = Path(__file__).resolve().parent
matched = base.parent / "matched-cutoffs"
sys.path[:0] = [str(matched / p) for p in ["", "four", "five"]]
from rings import masks, modes
import frag5
from continuum import positive

if not __debug__:
    raise RuntimeError("Enable assertions")
v = [0, 100000000, 100016688, 100128684, 100485952, 101818062, 104988830, 109963208]
D, N = defaultdict(int), defaultdict(int)
qmax = Q(9,20)


def contractions():
    rows, *lines = (base/"edge.dat").read_text().splitlines()
    assert rows == 'rows 2475348'
    for line in lines:
        t, *p = line.split()
        if t == 'D':
            m, w, z = map(int,p)
            assert 1 <= m <= 7 and 0 <= w <= 4 and z > 0
            D[w,m] += z*v[m]**2
        else:
            assert t == 'N'
            m,n,w,u,x,y,z = map(int,p)
            assert 0 <= w <= 4 and 0 <= u <= 4 and abs(x) <= 1
            assert x != -1 or u == w+1
            assert x != 1 or w == u+1
            N[w,u,x,y] += z*v[m]*v[n]
    assert all(N.get((u,w,-x,-y)) == z for (w,u,x,y),z in N.items())


def table(k):
    d = sum(z for (w,m),z in D.items() if w <= k)
    t = defaultdict(int)
    for (w,u,x,y),z in N.items():
        if max(w,u) <= k:
            t[x,y] += z
    assert d > 0
    assert all(x*x+x*y+y*y <= 13 and (z <= 0 or x == y == 0)
               for (x,y),z in t.items())
    return d,t


def exterior():
    d,t = table(4)
    u = Q(sum(t.values()), 2*d)
    assert u == Q(394870147303365036853936299698747003,
                  3131596376311905945860369039775484002)
    assert qmax*13 < 6
    slope = sum(-Q(z,6*d)*(x*x+x*y+y*y) for (x,y),z in t.items())
    assert 2*u+qmax*slope < Q(".328")
    print("PASS two complete clouds, zero-momentum threshold",2*u)
    for r in range(3,11):
        d0,t0 = table((r-1)//2)
        d1,t1 = table(r//2)
        a = defaultdict(Q)
        for (x,y),z in t0.items():
            if x == 0 or (r > 3 and x > 0):
                a[x,y] += Q(z,d0)
        for (x,y),z in t1.items():
            if x < 0:
                a[x,y] += Q(z,d1)
        for key,z in t.items():
            a[key] -= Q(z,d)
        lower = sum(a.values()) - qmax*sum(
            max(Q(0),z)*(x*x+x*y+y*y)/6 for (x,y),z in a.items())
        assert lower >= 0 and (r != 3 or lower > Q(".321"))
        if r >= 9:
            assert not any(a.values())
        print("PASS row",r,"surplus >=",(lower*10**9)//1,"/ 1e9")


def departure():
    # Singleton output columns for offsets -1,0. Correlations for two marks.
    V = np.zeros((15,2),dtype=object)
    gram = defaultdict(int)
    seen = set()
    for line in (base/"depart.dat").read_text().splitlines():
        m,tag,mass,*data = map(int,line.split())
        pairs = list(zip(data[0::2],data[1::2]))
        assert len(data) == 2*len(pairs) and len(dict(pairs)) == len(pairs)
        if m == 1:
            assert mass == 6**5 and tag not in seen
            seen.add(tag)
            for j,a in pairs:
                assert j in (-1,0)
                V[masks[2].index(tag),j+1] = a
        else:
            assert m == 2 and tag == 0 and mass > 0
            for i,a in pairs:
                for j,b in pairs:
                    gram[i-j] += a*b*mass
    den = 24**2*table(1)[0]
    g = Q(sum(map(abs,gram.values())),den)
    assert g < Q(".02770")
    print("PASS two-mark departure squared norm < 0.02770")
    return 2*6**5*(V@V.T),den


def interior(K,den):
    # Replay all charge-two, three-mark stars and the physical price sums.
    floors = frag5.verify([2],3,"neutral5")
    assert floors == [337632,437411,416244]
    _,terms,ix,_ = frag5.enumeration([2],3)
    prices = np.loadtxt(matched/"five"/"neutral5.txt",dtype=np.int64)
    for k,f in [(1,0),(2,0),(2,1),(2,32)]:
        H,d,I = frag5.star((2,k,f),ix,3)
        # Allow directions 0,1,4,5 only. The other two leave the core.
        indices = []
        for b in range(64):
            n = 2-b.bit_count()
            if n >= 0 and (b & ~f).bit_count()+k < 3:
                indices.extend([b & 12 == 0]*modes(n,b!=0).shape[1])
        assert len(indices) == len(d) and all(indices[:15])
        assert np.all(d[:15] == 1)
        B = (10**6*H-2*np.diag(d*prices[I]))[np.ix_(indices,indices)]
        T = B.astype(object)*den
        if f:
            T[:15,:15] += (80000*den)*np.eye(15,dtype=object)
        T[:15,:15] -= 14*10**6*K
        positive(T)
        print("PASS enhanced star",k,f,"order",len(T))
    # K uses 2 times the sum of the two column projectors. Factor 7 is paid
    # by every eligible outer ring. The charge-two prices are in millionths.
    assert min(floors[0], floors[1], floors[2]-80000) > 328000
    assert floors[2]-328000 > 88000
    d = table(1)[0]
    p = Q(D[0,1]+D[1,1],d)
    b = Q(D[0,2]+D[1,2],d)
    assert p < Q(".17530") and b < Q(".49614")
    debit = 2*(p+b)/7 + 2*p*Q(".02770")/Q(".088")
    assert debit < Q(".303")
    assert Q(".303")*Q("1.02")**2 < Q(".321")
    print("PASS boundary debit < 0.303, even 1.02 times the coupling is safe")


if __name__ == "__main__":
    contractions()
    exterior()
    interior(*departure())
