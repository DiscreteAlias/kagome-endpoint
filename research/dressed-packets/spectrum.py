"""Exact brackets for the grade-pair trial subspace of two copies of a packet."""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python assertions")


def phase(a, b, d, n):
    assert a*a+b*b == d*d
    if n < 0:
        b, n = -b, -n
    r, s = 1, 0
    for _ in range(n):
        r, s = r*a-s*b, r*b+s*a
    return Q(r, d**n), Q(s, d**n)


def cosine(x, y):
    a, b = phase(1048575, 2048, 1048577, x)
    c, d = phase(65535, 512, 65537, y)
    return a*c-b*d


def read(source):
    rows, *lines = source.read_text().splitlines()
    D, N = {}, {}
    for line in lines:
        key, *data = line.split()
        if key == "D":
            i, z = map(int, data)
            assert z > 0 and i not in D
            D[i] = z
        else:
            assert key == "N"
            i, j, x, y, z = map(int, data)
            assert i in D and j in D and abs(i-j) <= 1 and (i,j,x,y) not in N
            N[i,j,x,y] = z
    assert all(N[j,i,-x,-y] == z for (i,j,x,y), z in N.items())
    assert sorted(D) == list(range(1, 8))
    return rows, D, N


def matrix(D, N, t, off):
    # Twice the energy matrix. One packet at zero, the other at total momentum.
    A, B = {}, {}
    for (i,j,x,y), z in N.items():
        A[i,j] = A.get((i,j), 0) + z
        B[i,j] = B.get((i,j), 0) + z*(cosine(x,y) if off else Q(1))
    pairs = [(a,b) for a in D for b in D if a+b <= t]
    C = [[(A.get((a,c), 0)*D[b] if b == d else 0) +
          (B.get((b,d), 0)*D[a] if a == c else 0) for c,d in pairs]
         for a,b in pairs]
    assert C == list(map(list, zip(*C)))
    den = lcm(*(x.denominator for row in C for x in row))
    K = [[x.numerator*(den//x.denominator) for x in row] for row in C]
    mass = [2*den*D[a]*D[b] for a,b in pairs]
    return K, mass


def positive(K, mass, num):
    # Sylvester via fraction-free symmetric elimination with positive pivots.
    X = [[10**10*x for x in row] for row in K]
    for i,m in enumerate(mass):
        X[i][i] -= num*m
    last = 1
    n = len(X)
    for k in range(n):
        pivot = X[k][k]
        assert pivot != 0
        if pivot < 0:
            return False
        for i in range(k+1,n):
            for j in range(i,n):
                a, b = divmod(X[i][j]*pivot-X[k][i]*X[k][j], last)
                assert b == 0
                X[i][j] = a
        last = pivot
    return True


def compare():
    source = Path(__file__).resolve().parent
    rows, D, N = read(source / "result")
    assert rows == "rows 2475348"
    old = Q(158005315187393265766, 1250000000057496319383)
    v = [0, 100000000, 100016688, 100128684, 100485952, 101818062,
         104988830, 109963208]
    cost = Q(sum(z*v[a]*v[b] for (a,b,x,y),z in N.items()),
             2*sum(z*v[i]**2 for i,z in D.items()))
    assert cost == Q(394870147303365036853936299698747003,
                     3131596376311905945860369039775484002)
    assert cost < Q(".126092286443") and old - cost > Q(".0003119657")
    print("PASS one-excess upper bound", cost)
    reference, D0, N0 = read(source.parent / "expanded-packet" / "result")
    assert reference == "rows 1765390" and Q(sum(N0.values()),2*sum(D0.values())) == old
    tests = [
        (D0, N0, False, [4370591667,3195736464,2725119711,2570055097,2533749685,
                         2528498626,2528097917,2528085126,2528085043,2528085042]),
        (D0, N0, True,  [4370690729,3195835831,2725219242,2570154777,2533849454,
                         2528598420,2528197715,2528184923,2528184840,2528184840]),
        (D, N, False,   [4370772768,3195876697,2723844374,2566199783,2528207443,
                         2522371447,2521867178,2521846060,2521845730,2521845728]),
        (D, N, True,    [4370871829,3195976063,2723943909,2566299478,2528307233,
                         2522471267,2521967002,2521945884,2521945554,2521945553])]
    for ds, ns, off, seq in tests:
        for t, n in enumerate(seq, start=5):
            K, mass = matrix(ds, ns, t, off)
            assert positive(K, mass, n)
            assert not positive(K, mass, n+1)
        print("PASS", "dressed" if ds is D else "original",
              "off-axis" if off else "zero", "lower endpoints / 1e10", *seq)
    for _, _, _, seq in tests[2:]:
        assert Q(seq[4], 10**10) > 2*old
        assert Q(seq[5]+1, 10**10) < 2*old
    assert Q(tests[3][3][5]+1,10**10) < Q(".252247127")
    assert Q(tests[3][3][-1],10**10) > 2*cost
    print("PASS ten marks beat twice the previous one-excess benchmark at both momenta")


if __name__ == "__main__":
    compare()
