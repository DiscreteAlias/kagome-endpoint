"""Exact edge-current bounds and weighted row comparison for occupied seams."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable Python assertions")

base = Path(__file__).resolve().parent
v = [0,100000000,100016688,100128684,100485952,101818062,104988830,109963208]
D, N, S = defaultdict(int), defaultdict(int), {}
rows = "rows 2475348"


def load():
    header, *lines = (base.parent / "dressed-contact"/"edge.dat").read_text().splitlines()
    assert header == rows
    for line in lines:
        t, *terms = line.split()
        if t == "D":
            m, w, z = map(int, terms)
            assert 1 <= m <= 7 and 0 <= w <= 4 and z > 0
            D[w,m] += z*v[m]**2
        else:
            assert t == "N"
            m, n, w, u, x, y, z = map(int, terms)
            assert 1 <= m <= 7 and 1 <= n <= 7 and 0 <= w <= 4 and 0 <= u <= 4
            assert abs(x) <= 1 and (not x or u == w-x)
            N[max(w,u),x,y] += z*v[m]*v[n]
    header, path, *lines = (base/"seam.dat").read_text().splitlines()
    assert header == rows
    label, a, b = path.split()
    assert label == "path" and int(a) and int(b)
    print("PASS mixed path, first contraction and right coefficient", a, b)
    for line in lines:
        w, m, z, pairs = map(int, line.split())
        assert 1 <= w <= 4 and (w,m) in D and (w,m) not in S and z >= pairs >= 0
        S[w,m] = (z*v[m]**2, pairs*v[m]**2)
    assert all(sum(z for (u,m),(z,_) in S.items() if u == w) > 0 for w in range(1,5))


@lru_cache(None)
def norm(w):
    return sum(z for (u,m),z in D.items() if u <= w)


@lru_cache(None)
def kernel(w):
    t = defaultdict(Q)
    for (u,x,y),z in N.items():
        if u <= w:
            t[x,y] += Q(z,norm(w))
    assert all(x*x+x*y+y*y <= 13 and t.get((-x,-y)) == z and
               (z <= 0 or x == y == 0) for (x,y),z in t.items())
    return t


def weight(r):
    assert r >= 3
    return [100000,85350,84850,84430,84440,84440,84441][min(6,r-3)]


def penalty(t,q):
    # Upper bound on the lost part of the row sum, divided by q.
    xx = xy = yy = Q(0)
    for (x,y),z in t.items():
        u = z/8 if z >= 0 else z*(1-q*(x*x+x*y+y*y)/36)/8
        xx += u*x*x
        xy += u*x*y
        yy += u*y*y
    def passes(h):
        a = Q(h,10**12)
        return a >= xx and a >= yy and (a-xx)*(a-yy) >= (a/2+xy)**2
    lo,hi = -1,10**12
    assert passes(hi)
    while hi > lo+1:
        mid = (lo+hi)//2
        if passes(mid):
            hi = mid
        else:
            lo = mid
    assert passes(hi)
    return Q(hi,10**12)


def surplus(r,q):
    a = defaultdict(Q)
    for (x,y),z in kernel((r-1)//2).items():
        if x == 0 or (x > 0 and r > 3):
            a[x,y] += z*Q(weight(r-x),weight(r))
    for (x,y),z in kernel(r//2).items():
        if x < 0:
            a[x,y] += z*Q(weight(r-x),weight(r))
    for key,z in kernel(4).items():
        a[key] -= z
    if r >= 10:
        assert not any(a.values())
    return sum(a.values())-q*penalty(a,q)


def debit(r,ceiling,floor=0):
    if r%2 == 0:
        return Q(0)
    w = (r-1)//2
    numerator = sum((s-pairs/(2-ceiling))*d for (a,m),(s,pairs) in S.items()
                    for (u,n),d in D.items()
                    if a == w and u <= w and m+n+1 >= floor)
    return Q(numerator,2*norm(w)**2)/(1-ceiling)


def compare(q):
    t = kernel(4)
    c = sum(t.values())
    assert c == Q(394870147303365036853936299698747003,
                  1565798188155952972930184519887742001)
    assert 0 <= q <= Q("0.45") and q*13 < 6
    ceiling = c + q*penalty({p:-z for p,z in t.items()},q)
    assert ceiling < Q("0.297")
    unit = 10**12
    print("q <=",q,"C upper, scaled by",unit,":",-((-ceiling*unit)//1))
    print("R  row lower  debit upper  remainder lower  split remainder lower")
    for r in range(3,11):
        a = surplus(r,q)
        b = debit(r,ceiling,6 if r == 3 else 0)
        assert a >= b and (r >= 10 or a > b)
        print(r,(a*unit)//1,-((-b*unit)//1),((a-b)*unit)//1,((a-b/2)*unit)//1)
        if r == 3:
            assert a-b > Q("0.334")
            assert a-b/2 > Q("0.350")
            if q <= Q("0.15"):
                assert ceiling < Q("0.267")
                assert a-b > Q("0.350")
                assert a-b/2 > Q("0.365")
            if q <= Q("0.01"):
                assert a-b > Q("0.357")
                assert a-b/2 > Q("0.372")
            if q == Q("0.45"):
                print("R=3 debit without mark floor, upper",-((-debit(3,ceiling)*unit)//1))
                assert a-debit(3,ceiling) > Q("0.310")


if __name__ == "__main__":
    load()
    for q in (Q("0.45"),Q("0.15"),Q("0.01"),Q("0.000051"),Q(0)):
        compare(q)
