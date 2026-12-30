"""Check a phase-sensitive obstruction at the singleton cut by a dimer trial."""
from pathlib import Path
from fractions import Fraction as Q
import sys
import numpy as np
from scipy.linalg import solve

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "matched-cutoffs"))
from rings import masks, single, pair

if not __debug__:
    raise RuntimeError("Enable assertions")


def check():
    def distance(w):
        i, j = [t for t in range(6) if w >> t & 1]
        return min(j-i, 6+i-j)
    x = np.array([[0, 3, 8, 10][distance(w)] for w in masks[2]], dtype=object)
    z = np.array([[0, 3, -8, 10][distance(w)] for w in masks[2]], dtype=object)
    n = x @ x
    assert n == z @ z and np.all(x == abs(z))
    A, d = single(2)
    assert np.all(d == 1)
    low = Q(int(z @ A @ z), 2*n)
    assert low == Q(47,123)
    # Each bond can see either endpoint with an arbitrary relative phase.
    # Y/scale is only a trial. The 2 by 2 inequality uses Python integers.
    scale = 10**7
    for h in range(3):
        B, d, E = pair(3,h)
        assert B.shape == (256,256) and np.array_equal(B,B.T)
        U = (E @ x).T
        y = solve(B,U.astype(float),assume_a='pos')
        Y = np.array([[int(round(scale*t)) for t in row] for row in y],dtype=object)
        R = scale*(U.T@Y+Y.T@U)-Y.T@B@Y
        assert R[0,1] == R[1,0]
        # Sum the six incident edge bounds, each with factor 1/(12 n).
        for i in range(2):
            assert Q(R[i,i]-abs(R[0,1]),2*n*scale**2) > Q('0.6085')
    assert Q('0.6085')-low > Q('0.226')
    print('PASS equal probabilities, signed cost 47/123, positive return > .6085')
    print('PASS operator distance from diagonal > .113 at zero target')


if __name__ == "__main__":
    check()
