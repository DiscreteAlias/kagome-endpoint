# A direct lower bound with at most two internal neighbors

On any fixed nonempty support $S$ of marks, assume every center has at most two neighbors in $S$. On the space of charge $q$ and exactly this support, the direct compression of the Heisenberg cost obeys

$$
 H_{S,S}\succeq \tfrac{4}{25}q I .
$$

In particular **each one-excess triple costs at least $0.16$ before coupling to smaller supports**. This includes all disconnected triples. A single local term can add or remove at most one mark and cannot move a mark to a new site. Thus at fixed mark count distinct supports have no direct coupling.

## Local allocation

Sum the six triangles acting on a center to form a star. Allow bridges to its internal neighbors, with all other bridges at that star kept empty. Work in the full computational basis on the ring and allowed bridges, ignoring the requirement that a site stay marked. Compressing the resulting inequality to the physical direct block preserves its sign. If there are fewer than two allowed bridges, embed these states with the unused bridge slots empty in a star with two allowed bridges.

Let $r$ count particles on the ring and $b$ on the allowed bridges. The star preserves $n=r+b$. Charge each endpoint half of a bridge particle. The diagonal contribution of this star to excess is

$$
 d=r+b/2-1=n-b/2-1.
$$

Each occupied bridge is counted at both endpoints. Consequently $\sum_{i\in S} d_i=q$ on the required subspace. The local inequality $H_{\rm star}\succeq (4/25)d$ is enough. When $n\le1$, this follows from positivity and $d\le0$.

## Finite calculation

Two allowed bridge directions have separations one, two or three around the six-cycle. The bit masks 3, 5 and 9 represent them. In [direct.py](direct.py) the low six bits are ring occupations and the upper six bits are bridge occupations. The matrix $A$ represents $2H_{\rm star}$ in one fixed $n$ block. It has the sum of the six squared triangle counts on the diagonal and a unit entry for each exchange of an occupied and unoccupied site within a triangle. Skip exchanges that leave the allowed slots. The matrix $B$ has entries $2d$ on the diagonal.

For each of the three masks and each $n=2,\dots,8$, the checker verifies $25A-4B\succ0$ by the fraction-free positive pivot test in [continuum.py](../continuum.py). There are 21 tests of order at most 70. The small matrices have entries of magnitude below 1500 before conversion to arbitrary-precision integers. The bound uses only the direct compression. The separate return calculation accounts for mixing between triples and pairs.
