# A stronger one-excess packet and a two-excess threshold test

At the Heisenberg point, in the normalization of [kagome-endpoint](https://github.com/DiscreteAlias/kagome-endpoint/tree/428edd2b4e084f6e8ffbd962fd0eade944a8d9bf), the 1,765,390-row packet in `wave.xz` gives these **computer-assisted upper bounds** for compatible square sides $L=9,12,15,\ldots$.

$$
\begin{aligned}
 E_9(1,1)&\le \frac{158005336202092174582}{1249999961059161656391}
  <0.12640428,\\
 E_L(1,1)&\le U_*=\frac{158005315187393265766}{1250000000057496319383}
  \simeq 0.1264042521441004 && (L\ge12).
\end{aligned}
$$

Consequently $W(1)\le\varepsilon(1,1)\le U_*$. A small change of weights also proves $\varepsilon(1,1)<U_*$. The upper bound improves on the [previous packet](https://github.com/DiscreteAlias/kagome-endpoint/tree/428edd2b4e084f6e8ffbd962fd0eade944a8d9bf/research/corrected-packets) by more than $0.00094141954$. Denote that previous upper bound by $U$.

A pair of separated packets restricted to **at most nine marked centers** gives a negative direction at the old shift $2U$. This limits what a fixed threshold can prove. The example does not establish attraction or decide whether the bulk width equals the limiting cost of one excess flip.

## Verification status and replay

The geometry and physical interpretation follow the linked project. The width comparison and fixed-excess limit use the earlier results in its [proof guide](https://github.com/DiscreteAlias/kagome-endpoint/blob/428edd2b4e084f6e8ffbd962fd0eade944a8d9bf/PROOFS.md). These new contractions, periodic tests and two-packet estimates are outside Lean. Development used AI assistance.

Run from this directory on 64-bit Linux with Bash, xz, GNU coreutils, `cmp`, Python 3 with assertions and GNU C++17 supporting signed `__int128`. Allow about 2 GiB of RAM, 150 MiB of temporary disk and several CPU minutes. The full check uses no network.

```sh
sha256sum -c SHA256SUMS
bash run.sh
```

`bash run.sh quick` checks the digest of the packet and recomputes deductions from the saved integer tables. The full run verifies the decoded row stream (SHA-256 `0500e56e3962d499db6b31765beb38c17f11482533f3cd97d94735171c30bf95`) and rebuilds `result` in two ways, compares both byte for byte, reconstructs `tori`, then checks the fractions and inequalities. Per-record products use 128-bit integer arithmetic. The large signed accumulations in the local contractions use checked additions. The periodic denominator scaling uses checked multiplication. The build enables overflow traps and standard-library assertions. Python uses arbitrary-precision integers for the rational comparisons.

## Trial and normalization

Each line of the decompressed file contains a signed integer and sorted triples $(x,y,j)$, anchored by the first triple at $(0,0)$. The coarse coordinates have six directions $(1,0),(0,1),(-1,1)$ and their negatives. Ring labels $1$ through $63$ follow the [original conventions](https://github.com/DiscreteAlias/kagome-endpoint/blob/428edd2b4e084f6e8ffbd962fd0eade944a8d9bf/research/corrected-packets/packet.cpp). Label 1 is the empty ring. Labels $2,4,8,16,32$ are five orthogonal one-particle vectors perpendicular to the alternating vector. Other ring labels are the occupied bit sets. A missing ring is the alternating one-particle vector with squared norm six. Labels $64,65,66$ occupy the bridges in the first three directions. A mark is either a changed ring or an endpoint of an occupied bridge. A word has between one and seven marks. Its excess is one, counting one per bridge and the deviation from one particle at each changed ring.

The starting support was the earlier corrected mobile trial. We refit its amplitudes, ranked additional words by their estimated residual contributions, added 740,000 candidates, and refit again using diagonally scaled inverse iterations. The final amplitudes were rounded to integers and zeros discarded. This selection was numerical. The supplied integers specify the complete state and suffice for verification.

Write $\phi_a$ for the weighted sum of words with $a$ marks at anchor zero. Use an orthogonal product basis with each reference ring normalized by division by $\sqrt6$, making the same division on any replacement. A word with $r$ changed rings of squared unscaled norms $w_i$ has squared norm $6^{-r}\prod_i w_i$. We multiply both forms by $6^6$. The fields of `result` are

$$
 D_a=6^6\|\phi_a\|^2,\qquad
 N_{ab}(d)=6^6\langle T_d\phi_b,\,2H\phi_a\rangle .
$$

Missing entries mean zero. Each translated basis word has a unique first token. Hence different anchors are orthogonal in the norm. The zero-momentum quotient is $\sum_{a,b,d}N_{ab}(d)/(2\sum_aD_a)$. On the plane, take the sum of the translates in a growing square, with the reference outside. Each fixed displacement in the energy then carries an overlap fraction tending to one. A guard of reference rings surrounds every finite trial. This proves the limit upper bound directly.

At occupation $j$ on a triangle, $2H$ has diagonal $j^2$ and unit exchanges between unlike sites. `scatter.cpp` applies these exchanges and reanchors each output. `group.cpp` groups the entire state outside one acting ring and its incident bridges. It evaluates each triangle by a Gram matrix of the sum of the lowering operators plus $j(j-1)$ on the diagonal. Both methods keep the signs before summing. The local term on an alternating ring with empty incident bridges vanishes by cancellation. Both programs are adaptations of the earlier corrected-packet checkers. They use the same physical conventions and different contraction algorithms.

To check strictness, multiply every coefficient on five-mark words by $1+2^{-24}$. Multiply the corresponding $D_a$ by the square of that weight and $N_{ab}$ by the weights at its two ends. The quotient falls below $U_*$ by more than $7\cdot10^{-17}$ in exact arithmetic. This small difference establishes strictness.

## Finite tori

For a coarse center $(x,y)$ the fine coordinates are $(x-y,x+2y)$. The translation subgroup modulo $L$ has size $g=L^2/3$. Translate every term over that subgroup. The [coloring argument](../corrected-packets/README.md#geometry-and-the-trial-state) explains why translating the offsets partitions the periodic spins and triangles. Each excess-one word has trivial stabilizer. Invariance under a translation of order $h>1$ would put its ring and bridge contributions in orbits of size $h$, forcing $h$ to divide one. The offsets and their plane identities are in the [geometry proof](https://github.com/DiscreteAlias/kagome-endpoint/blob/428edd2b4e084f6e8ffbd962fd0eade944a8d9bf/physics/Kagome/Endpoint/RingGeometry.lean). Both endpoints of every occupied bridge are included in the coordinate-diameter check.

`periodic.cpp` places every active center at the origin in turn, groups the exterior modulo $L$, and sums all ordered pairs with the same exterior. It uses the local Gram matrix from `group.cpp`. For the norm, the local configurations must agree too. A coincident configuration is counted at each of its $m$ marks, so the program divides its contribution by $m$ with common multiple 720720. After division by $g\,6^{g-6}$ in the unnormalized ring convention, the output records $N$ for the doubled energy and $720720D$ for the squared norm.

At side nine there are 159 pairs of coincident translates. Counting both orders, their signed norm contributions are $143504701966656$ and $-221501371292640$. The difference survives in the quotient. There are no skipped rows. At sides 12, 15, 18, 21 and 24 both contractions equal their plane values. The coordinate diameter is at most eight in each fine direction. Relative to an acting center the possible differences between matching coordinates in two records are bounded by 16. Hence for $L>16$ every comparison agrees with its plane version. This covers all larger compatible sides.

## Why the previous threshold fails by nine marks

Set $U=554530308640414106860/4354528122459928705173$. The cutoff $t$ here bounds the number of marked centers. The total excess is always two.

**Momentum fibers.** Work with the orthonormal product words of excess two and at most $t$ marks. Each has a finite nonempty marked set, so its common translation orbit is free. Choose one representative per orbit. For a fixed momentum $k$, sum matrix elements against common translates of the other representative with the character at $k$. Each such sum is finite because only local exchanges at marked centers contribute. Equivalently, take the limit of normalized character sums over growing squares of common translations. For each fixed displacement the fraction of overlapping translates tends to one.

This prescription gives a bounded self-adjoint operator on the space of square-summable orbit coefficients. Indeed, on a triangle of occupation $j$, the matrix of $2H$ is positive semidefinite by the Gram identity above and has nonnegative entries with row sum $3j\le9$. The sum of the six triangle costs at a center $z$ annihilates words unmarked there. It is therefore bounded above by $27P_z$, with $P_z$ the projection onto words marked at $z$. The sum of these projections is at most $tI$ on this space. The bound $0\le H\le 27tI$ on the compression passes to the common-translation limit at each $k$.

**Separated trial.** Take a left packet at coarse anchor $X$ and a right packet at $Y$. Let $Y-X$ range over a translate of $\{0,\ldots,R-1\}^2$ with $R=65536$, starting at $(100,0)$ or farther to the right. Use the total momentum character $\exp(i k\cdot Y)$, or its conjugate under the opposite Fourier convention. Retain only count pairs $a+b\le t$. This projects the two packets jointly. It correlates their mark counts, and their physical supports remain far apart.

The verification in `group.cpp` bounds every marked center within distance 12 of its anchor. Each packet has at least one mark. The two sets can be recovered uniquely by the large gap in the first coordinate, and then by the first token on each side. A local exchange can change the support by at most one neighboring mark and cannot connect the two sets. For a matrix element the untouched packet must match exactly, including its anchor. On the other packet use the same $N_{aa'}(d)$ as above. The sum over the common translation is removed in a momentum fiber, leaving only the finite relative-coordinate sum. This is a normalizable trial in that fiber. Equivalently, large finite windows in the common translation approach the fiber quotient.

Define the overlap factor $h_R(d)=\prod_{i=1}^2 \frac{\max(0,R-|d_i|)}{R}$. There are $R^2 h_R(d)$ relative positions for which the displaced pair is still allowed. The left contribution has no phase and the right contribution carries the character at $d$. Pairing opposite displacements gives the real cosine. The quotient in this trial is

$$
 \mathcal{E}_t(k)=\frac{
 \displaystyle\sum_{a,a',d} N_{aa'}(d) h_R(d)
 (1+\cos(k\cdot d))\sum_{b\le t-\max(a,a')}D_b
 }{2\displaystyle\sum_{a+b\le t}D_aD_b}.
$$

At the rational off-axis phases
$$
 (e^{ik_1},e^{ik_2})=
 \left(\frac{1048575+2048i}{1048577},
       \frac{65535+512i}{65537}\right)
$$
the exact test gives $0.253497634924<\mathcal{E}_9(k)<0.253497634925$. This is below $2U$ by more than $0.00119370845$. The quotient exceeds $2U_*$. At eight marks this particular test gives approximately $0.25816511$. It does not locate the first crossing among all states.

Even on the whole square $|k_i|\le 0.04$, $\mathcal{E}_9(k)<0.25449<2U$. In terms with negative $N_{aa'}(d)$ use $\cos(k\cdot d)\ge1-(0.04)^2(|d_1|+|d_2|)^2/2$. For positive terms use $\cos(k\cdot d)\le 1$. The displacements are finite and `compare.py` evaluates this bound with rational numbers.

Place arbitrarily many relative boxes farther to the right with gaps greater than 100. They give orthogonal states with zero cross matrix elements because even one exchange cannot link those boxes. Their entire linear span has the same Rayleigh quotient. The min–max principle therefore puts the bottom of the essential spectrum of the through-nine fiber at or below this trial energy. The obstruction comes from arbitrary separation. It cannot establish a bound pair.

Finally, replacing $U$ by a better strict upper bound faces the same issue at sufficiently many marks. Two remote copies of the slightly reweighted one-excess state above already give an energy below $2U_*$ at zero momentum with at most fourteen total marks, using a relative square of side $2^{64}$. At this cutoff all count pairs are allowed. The spectator norm cancels and `compare.py` checks the resulting finite sum with the overlap factor above. A physical nonbinding result must compare with the actual separated energy.
