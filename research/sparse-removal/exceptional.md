# Using the area of the failures in particle removal

Continue the [occupied-box argument](README.md). At the Heisenberg point put $B=2^{96}\Gamma$. For any integer $r\ge1$ set
$$
 R_r=\left\lceil [9(27r+130)B]^4\right\rceil,\quad
 q=2^{200}R_r,\quad R'=1000q,\quad
 a=2^{30}\Gamma,\quad L'_r=R'\exp(a).
$$
We obtain
$$
 \boxed{\quad e_r-e_{r-1}\ \ge\ (2^{35}\Gamma (L'_r)^2)^{-1} .\quad} \tag{1}
$$
The exponent has decreased from $20000\cdot2^{96}\Gamma$ to $2^{30}\Gamma$. It remains very large. Use $r=2$ for the hole channel in the [relative spatial enclosure](../line-cuts/exterior.md). This is an analytic argument outside Lean.

## Averaging the occupied boxes

Take a normalized lowest vector of a finite principal matrix of charge $r$, of energy $\lambda\le27r+1$. Tile the plane by squares of $R'$ by $R'$ centers, averaging over both integer offsets. We claim
$$
 \mathbb E_{\rm grid}\langle N_{R'}(M)\rangle\le 2^{25}\Gamma\lambda . \tag{2}
$$
As [before](README.md#how-many-boxes-can-be-active), $\langle D^2\rangle\le R_r$ and $B\lambda\ge1$. On measuring physical occupations in the tori let $F,Z$ count failures at $\tau$ and switches plus ambiguities, with expectations $f,z$. The [counting inputs](../line-cuts/sharper.md#retaining-the-counting-inputs) hold unchanged since the signed term is $-6r\le0$. In particular $f+z\le B\lambda$. Call a vertex exceptional if it fails at $\tau/2+1$ or has a switch or ambiguity. Their number is at most $F+Z$.

With probability tending to one there is no complete nonexceptional line with nonexterior winner. Work on that event with $F+Z\le q$. Every $D_x=1$ lies within $q$ fine horizontal steps of an exception. Otherwise a nonexceptional segment of $q+1$ vertices starting there would have a single nonexterior winner, requiring an exception on each of $q+1$ different transverse lines.

Let $h=2^{19}-1$ and $V=1+3h(h+1)$. A failure at $\tau/2+1$ forces $V$ failures at $\tau$ in the ball of radius $h$ as in the [strip estimate](../line-cuts/windows.md#counting-physical-defects-in-the-strips). Fine displacements of maximum norm at most $q+h$ change both real coarse coordinates by at most $q+h\le2q$. Thus every box meeting $D$ has a switch or ambiguity in its enlargement by $2q$ on all sides, or at least $V$ failures there. Enlarge the half-open geometric squares of side $R'$ containing their lattice centers. Even at fractional coarse coordinates the mean multiplicity of these enlargements is $(1+4q/R')^2<1.01$. The possible lower corners in one axis run over the integers in a half-open interval of length $R'+4q$, each counted once across all offsets. Take the torus sufficiently large for the finite support and all these enlargements.

The boxes meeting $D$ on $F+Z>q$ contribute at most
$$
 \sqrt{R_r B\lambda/q}\le2^{-100} B\lambda
$$
by Cauchy–Schwarz and Markov. The event of a complete nonexceptional line with nonexterior winner contributes $o(1)$ by the same second moment. Thus the mean number of boxes meeting $D$ is bounded by $1.01(f/V+z)+2^{-100}B\lambda$, with the uniform upper bounds for $f,z$ substituted before taking the torus limit. Apply [the local estimate (2)](../line-cuts/windows.md#a-local-estimate-on-an-arbitrary-set) with $b=10$ to each box. Summing gives at most $22\lambda$ plus $2.1$ times the mean count for $D$, proving (2).

## Removal at the larger inner scale

Use the [same distance and cutoff](README.md#smooth-distance-to-a-removal-site) with $R',L=L'_r$ in place of $R,L_r$. For nearest-mark distance $d>R'$ the soft distance is at least $0.99d$. Indeed $9(d+1)\le44^{d/100}$ holds at $d=1000$ and propagates by ratios. The estimate $\sum_z f_z^2\le49L^2N_{R'}(M)$ is unchanged. For $\sum_z w_z^2$ the cost per occupied box is at most
$$
 9+\sum_{R'<j\le3L}\frac{8j+4R'-4}{(0.99j)^2}
 \ \le\ 9+\frac{8\log(3L/R')+4}{0.99^2}
 \ \le\ 8.25a .
$$
Here $j$ is distance from the box containing a nearest mark. The shell count is the difference of two squared side lengths, and the sums of $1/j$ and $1/j^2$ use decreasing integrands.

The functions $f_z,w_z$ are independent of the auxiliary tiling, so average over offsets. The [localization error](README.md#applying-particle-removal) is at most
$$
 \frac{1.8\cdot8.25\cdot2^{25}\Gamma}{a}\lambda <\lambda/2 .
$$
The sum of squared removal norms is at most $9\cdot49L^2\cdot2^{25}\Gamma\lambda$. The summed numerator shifted by $\lambda$ is at most $-\lambda/2$, giving (1) by selecting one removal and passing to the infimum. All scalar bounds are checked by `python3 -B research/line-cuts/windows.py` from the repository root.
