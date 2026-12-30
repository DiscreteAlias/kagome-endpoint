# Charged interfaces and droplets with two crystal colors

Consider the spin-$1/2$ kagome Heisenberg model at exchange one. Write $H$ for the saturation cost, $R$ for the excess down-spin count relative to $7/9$, $e_1$ for the one-excess infimum and $W$ for the [bulk width](../critical-field/pressure.md). We use
$0<W\le e_1<0.1261$ by [positivity of the bulk plateau](https://github.com/DiscreteAlias/kagome-plateau/tree/134660152fe7447650a9f17acf45048b853a271c) and the [one-excess packet](../dressed-packets/README.md).

We prove a positive energy per unit length at $e_1$ for two classes of color-changing interfaces. The first keeps the boundary rings in fixed particle-number sectors and allows **every spin between the two rows of rings to fluctuate**, including the bridges touching those rings. The second has a wider active region and uses empty crossing bridges. In both classes the wall can be charged and fully entangled along its length. There is no mark cutoff.

For closed droplets there are also inequalities on the **full Hilbert space**, with explicit transfer terms. They distinguish the energy of the interface from possible gains inside either bulk region. In particular a droplet of either class with excess proportional to perimeter cannot approach $W$ in cost per excess, even with an arbitrary core. This leaves open wider or more strongly coupled interfaces, droplets with volume-order charge and the comparison of $W$ with $e_1$.

All decimal constants are exact. Development used AI assistance. These arguments are outside Lean. The narrow-wall proof is analytic. The wider wall uses a finite integer check described [below](#integer-replay).

## Geometry and straight walls

View the physical spins as the edges of the fine triangular lattice with steps $(1,0),(0,1),(-1,1)$ and their negatives. In fine coordinates $(x,y)$ put
$$
 s=x-y,\qquad r=x+2y,\qquad t=y.
$$
Thus $r=s+3t$. The color of a ring center is $s\bmod 3$. A star consists of the six faces incident at that center. Each color alone tiles the faces by stars.

Put rows of ring centers at $s=0,k$, keeping the exterior stars of the respective colors. The uncovered strip has width $w=k-3$. Its faces, written in $(s,t)$ coordinates, are
$$
 F_{i,t}^\pm=\{(i,t),(i+1,t-\epsilon_\pm),(i+2,t-1)\},
 \quad 1\le i\le w,\quad \epsilon_+=0,\quad\epsilon_-=1 .
$$
The crossing spins $D$ are edges joining columns $1,2$ or $w+1,w+2$. Each touches one bulk star and one strip face. Set them to vacuum when defining the two *reset bulk* operators $H_B,R_B$. These are sums over all bulk faces with the crossing spins traced out and replaced by vacuum. Equivalently they are operators on the remaining sites tensored with identity on $D$. All face charges use $j/2-1/6$, where $j$ counts occupied spins on that face. Thus $R_B$ counts particles strictly inside the two bulk parts, minus one per retained star. Write $N_D=\sum_{a\in D}n_a$.

Let $K_B$ denote the sum of hopping terms $X_{ab}/2$ on bulk faces between a crossing spin and either of the two other spins. Here $X$ exchanges $10,01$ and vanishes on $00,11$. Write $K_D$ for the corresponding sum over all bonds touching $D$, each counted once, including on strip faces. Take periodic ends with a longitudinal period $T$ large enough that the local patches have no identifications. We obtain
$$
 H-\lambda R \ \succeq\ H_B-\lambda R_B+Z+(\sigma T-C)I. \tag{1}
$$

| $k$ | $w$ | $\lambda$ | $Z$ | $\sigma$ |
|---:|---:|---:|---|---:|
| 4 | 1 | 0.1265 | $K_B+0.0005N_D$ | $0.1265/3$ |
| 5 | 2 | 0.1265 | $K_B+0.0005N_D$ | $0.0002$ |
| 5 | 2 | 0.1300 | $K_D+0.87N_D$ | $0.010$ |
| 7 | 4 | 0.1300 | $K_D+0.87N_D$ | $0.003$ |

Here $C=0.365$ in the second row and zero in the others. Only the difference between the total and reset bulk operators is needed, so (1) is local to the wall even on an infinite cylinder. The proof uses only the strip faces and the change on the adjacent bulk faces. Several disjoint walls with the same $\lambda$ can be summed. There is no periodicity assumption on the state.

A fixed particle number on each boundary ring, including the usual alternating one-particle state, makes $\langle K_B\rangle=0$. The weaker condition of no net hopping gain into the bulk suffices. For the last two rows, empty crossing spins give $\langle Z\rangle=0$. At zero bulk excess, each of these conditions already gives a strict per-excess comparison with $e_1$ for long walls. The count of particles outside the reset bulk includes all occupied crossing spins.

## A closed droplet with an arbitrary core

Take an integer $n\ge7$. Use the following stars in the plane.

* The exterior consists of the color-zero centers outside the open square $0<s,r<3n$.
* The core consists of the color-one centers with $k\le s,r\le 3n-5$. Choose $k=4$ for the narrow droplet or $k=7$ for the wider droplet.

All remaining faces form the wall, including its corners. Define $D$ by the edges between bulk and wall faces. Write $B$ for the union of the exterior and core. The same definitions work in a large torus containing the droplet, with the color-zero tiling elsewhere. The resulting inequalities hold for arbitrary states.
$$
 H-\lambda R \ \succeq\ H_B-\lambda R_B+Z+\tau_n I. \tag{2}
$$

| Droplet | $\lambda$ | $Z$ | $\tau_n$ | $\lvert D\rvert$ |
|---|---:|---|---:|---:|
| Narrow | 0.1265 | $K_B+0.0005N_D$ | $0.084 n-3.5$ | $16n-28$ |
| Wider | 0.1300 | $K_D+0.87N_D$ | $0.026 n-6.08$ | $16n-36$ |

### What is excluded

For a plane trial use guarded finite disturbances relative to the exterior crystal. Each reset bulk part separately satisfies $H_j\ge W R_j$. Indeed each is a union of stars of one color, with empty crossing bridges, so it extends with that crystal everywhere else. Translate the core color if necessary. This argument works on reduced density matrices by resolving charge sectors. It does not require the two bulk parts to be independent.

Let $E=\langle H\rangle$, $m=\langle R\rangle>0$, $z=\langle Z\rangle$ and $b=\langle R_B\rangle$. Then
$$
 E-e_1m \ \ge\ (\lambda-e_1)m+\tau_n+z-(\lambda-W)b . \tag{3}
$$
In particular a nonpositive reset bulk excess and $z\ge-o(n)$ rule out every large such droplet as an improvement on $e_1$. For a positive bulk excess, a trial at or below $e_1$ must have
$$
 b\ \ge\ \frac{(\lambda-e_1)m+\tau_n+z}{\lambda-W}.
$$

There is a stronger conclusion for an arbitrary core. Put $H_S=H-H_B$. It is nonnegative in expectation **after dropping the bulk transfers** since $H_S-K_B$ is the strip cost plus nonnegative diagonal terms on the bulk faces. For the wider case $H_S-K_D$ is also positive, by the reset strip cost and nonnegative diagonal terms. With $K=K_B$ or $K_D$ as applicable, interpolate this fact with (2). For $0\le\mu\le\lambda$,
$$
 E-\mu m \ \ge\ \langle H_B-\mu R_B\rangle
       +\langle K\rangle +\frac{\mu}{\lambda}\big(\tau_n+z-\langle K\rangle\big). \tag{4}
$$

* At $\mu=W$, if $\langle K\rangle\ge-o(n)$, the right side is at least $(W/\lambda)\tau_n-o(n)$. No sequence with $m=O(n)$ and that transfer condition approaches $W$ in ratio.
* At $\mu=E/m\le e_1$, under the same condition, some reset bulk part must beat **the entire trial's ratio** for all large $n$. In that part some positive charge sector beats it too. This follows because $E/m\ge W>0$, and zero or negative charges cannot have negative relative cost. The wall can be removed in a search for a strict improvement in this class.
* Without any assumption on transfer, approaching $W$ with $m=O(n)$ forces $-\langle K\rangle\ge(W/\lambda)\tau_n-o(n)$. Thus an extensive kinetic gain across the specified cuts is necessary.

The small-transfer condition includes sublinear expected occupation of the crossing spins. In fact
$$
 |\langle K\rangle|\le d\sqrt{|D|\langle N_D\rangle},\qquad
 d=2\ \text{for } K_B,\quad d=4\ \text{for } K_D,
$$
by Cauchy–Schwarz on each exchange, assigning it to a crossing endpoint. For $K_B$ it also suffices that the expected number of boundary rings outside their one-particle sectors is $o(n)$. A bulk transfer changes its ring count by one. Inserting the projections onto one particle and its complement on both sides of the term bounds its expectation in absolute value by twice the norm of the term times the square root of that ring's failure probability. Each ring is used at most twelve times.

### A local test on unrestricted ground states

Let $0<\mu\le W$. A ground state on any compatible torus large enough to contain this square obeys
$$
 -\langle K\rangle\ \ge\ \frac{\mu}{\lambda}
       \left(\tau_n+z-\langle K\rangle\right).
 \tag{5}
$$
Indeed the competitor that keeps the reset exterior and fills the entire hole with the color-zero crystal has relative energy $\langle H_{\rm ext}-\mu R_{\rm ext}\rangle$. The discarded core has $\langle H_{\rm core}-\mu R_{\rm core}\rangle\ge0$ by its plane extension. Now use (4), which as an operator estimate requires no restriction on $m$. This uses no assertion about positivity of the finite torus energy at $W$. In particular each translated pair of cuts with $\tau_n>0$ must carry at least $(\mu\tau_n/\lambda)^2/(d^2|D|)$ expected particles in every such ground state. The bound also passes to local limits. At $\mu>W$ up to $\lambda$, subtract $8(\mu-W)$ times the number of core stars from the right side of (5), using $R_{\rm core}\le8$ per star on average by counting sites.

## Proof for free crossing spins

On a face $f$ with $j$ particles the doubled cost $2h_f$ has diagonal $j^2$ and unit exchanges. Its minima at $j=0,1,2,3$ are $0,0,3,9$ in doubled units. On a bulk face the change in $H-\lambda R$ from the reset to the original state, apart from $K_B$, is at least $(1-\lambda)n_a/2$ for its crossing spin $a$. Each such spin meets just one bulk face. Pay the other half of its chemical potential on the strip side, leaving $(1/2-\lambda)n_a=0.3735n_a$ at $\lambda=0.1265$. Reserve $0.0005n_a$ for (1) and (2).

On a strip face with $\ell=1$ or $2$ crossing spins, write $h_f^0$ for its cost with them empty. Then
$$
 h_f+0.373\sum_{a\in f\cap D}n_a
 \ \succeq\ \kappa_\ell h_f^0,
 \qquad \kappa_1=0.427,\quad \kappa_2=0.27. \tag{6}
$$
At count one the cost is half the all-ones matrix. Minimizing its quadratic form plus the penalty over the $\ell$ crossing amplitudes gives the factor $0.373/(0.373+\ell/2)$, sufficient for each stated constant. For counts two and three use $h_f\ge1.5$ and $\|h_f^0\|\le2$. A width-one pair of faces has just one noncrossing spin. Its cost after (6) is at least $0.27$ times that occupation, covering $\lambda$ and leaving $\lambda/3$ per period.

For width two the noncrossing spins form a single chain. In order the faces can be taken as $F_{1,t}^-,F_{1,t}^+,F_{2,t}^-,F_{2,t}^+$, followed by $F_{1,t+1}^-$. Consecutive faces share the chain spin between them. After (6) each face gives a bond of the chain with $\kappa=0.427$. Drop the nonnegative nearest-neighbor repulsion. For $M$ consecutive bonds and $M+1$ sites the remaining lower bound is
$$
 \sum_{a=1}^M\left[
 \frac{\kappa-\lambda}{2}(n_a+n_{a+1})
 +\frac{\kappa}{2}X_{a,a+1}+\frac{\lambda}{6}
 \right]. \tag{7}
$$
Adding $(\kappa-\lambda)/2$ times each endpoint occupation gives the full on-site coefficient. In the ordered occupied-site basis an open nearest-neighbor hop passes no other particle. Hence the operator without the constant is the sum on exterior powers of the one-particle matrix with diagonal $\kappa-\lambda$ and nearest-neighbor entry $\kappa/2$. Embed in a very long periodic one-particle chain with all extra sites empty in the trial. Its one-body density matrix $\gamma$ satisfies $0\le\gamma\le I$ by fermionic exclusion, and each normalized plane wave has expectation at most $(M+1)$ divided by the chain length by support. Discarding the contributions of positive one-particle energies and passing to the integral bounds the energy below by $-(M+1)I_0$, where
$$
 I_0=\frac{1}{\pi}\int_0^\pi [\lambda-\kappa(1-\cos x)]_+\,dx
 <\frac{\lambda}{6}-0.00005.
$$
Indeed the integrand before taking the positive part decreases, is positive at $0.78$ and between $-0.004$ and zero at $0.8$. Thus $\pi I_0\le0.8(\lambda-\kappa)+0.71736\kappa+0.00008$. The elementary estimates follow from the alternating sine and cosine series, and $\pi>3.14$ suffices. The [rational check](checks.py) verifies these comparisons. Consequently (7) costs at least $0.00005 M-0.322$, allowing for both endpoints and the extra site. On a periodic chain first discard one face at cost at most $\lambda/3$ by its face spectrum. Then $M=4T-1$ and the total loss relative to $0.0002 T$ is at most $0.322+0.00005+\lambda/3<0.365$.


## Proof for the wider wall

For the last two rows of (1), subtract $K_D$. Each crossing spin then contributes at least $(1-\lambda)n_a$ above the reset cost. All omitted density interactions are nonnegative. We need a bound only on the strip with crossing edges empty. Write
$$
 L_f=h_f^0-\lambda(j_f^0/2-1/6),\qquad\lambda=0.13.
$$
Here the zero superscript on the count uses only the remaining spins. We verify a local inequality
$$
 A=\sum_f c_f L_f+P-gP\ \succeq\ \delta I. \tag{8}
$$
The map $g$ acts on operators by moving every spin through the indicated lattice symmetry. The coefficients form a partition of unity under translates by $g$. The adjustment $P-gP$ cancels on summing over a full period. There is no restriction on correlations across overlapping copies.

* For width two take $g(i,t)=(i,t+1)$, all four faces at $t=0,1$, $c_f=1/2$, $P=0$ and $\delta=0.010$.
* For width four take the glide $g(i,t)=(7-i,t+i-3)$, whose square translates by one. The seeds are $F_{1,0}^+,F_{1,0}^-,F_{2,0}^+,F_{2,0}^-$ in that order. Use the three images $g^a,g^{a+1},g^{a+2}$ of each seed, with respective starts $a=2,2,0,1$. Each weight is $1/3$ and $\delta=0.0015$. These seeds give precisely the four orbits of strip faces. There are two patches per period, giving $0.003$ per period.

The width-four patch has 17 spins. Sort its edges lexicographically by their sorted endpoints in $(s,t)$ coordinates. Take the ordered list of spins whose images under $g$ also occur in the patch. There are twelve. For the 78 unordered pairs with repetition on that list, in lexicographic order, use the coefficients in [walls.py](walls.py) in millionths. A repeated index contributes its number operator and a distinct pair contributes $X_{ab}$, with no half factor. Their sum with these coefficients is $P$. In particular $\|P\|\le0.439945$. The coefficients can be searched for by successively imposing (8) on low eigenvectors as linear constraints in the entries of $P$. Only their direct verification is used here.

### Why small occupation blocks suffice

The identity coefficient from the reference terms in (8) is $C=2\lambda/3$, larger than $\delta$. The remaining operator $A-CI$ is a number-preserving one-particle operator plus nonnegative density interactions. Check (8) at counts $1,\ldots,q_0-1$, and check $A-CI\succeq0$ at $q_0$. Use $q_0=3$ at width two and $q_0=5$ at width four.

For clarity, write $A-CI=U+V$ for the one-particle and two-particle parts. If it is positive at count $q-1$ then at count $q$ one has
$$
 0\preceq \sum_a b_a^\dagger(U+V)b_a=(q-1)U+(q-2)V ,
$$
where $b_a$ removes a particle at spin $a$, giving zero on vacancy. For a hop, the removed particle must be a spectator, giving the factor $q-1$ without any sign. For an occupied pair it must avoid both sites. Since $V\succeq0$, positivity propagates to $q$. Count zero is automatic. The largest test has order $\binom{17}{5}=6188$.

## From straight segments to the droplet

The coarse steps in $(s,r)$ are, up to sign, $(3,0),(0,3),(3,-3)$. The removed exterior square has side $n-1$ in centers. The core has side $n-2$ or $n-3$ respectively. A square of side $a$ cuts $2(a+a+2a-1)=8a-2$ bridges. The two boundaries are disjoint. Indeed different-color star centers here have separation at least four in $s$ or $r$, excluding a shared face, and two opposite centers across a common outer edge would have the same color. This proves the counts of $D$ in (2). Subtract six times the core area in centers from six times the removed area. This leaves $12n-18$ or $24n-48$ wall faces respectively.

Use $T=n-6$ periods per side at shifts $t=2,\ldots,n-5$. At low $s$ use width one or four. At high $s$ use width two in the coordinates $(3n-s,3n-r)$. Exchange $s$ and $r$ for the other two sides. These transformations are fine lattice isometries. For width one use the two faces at each shift. For the narrow width-two sides use four consecutive faces per shift. For the wider droplet use the patches of (8), including both the patch and its glide at each shift on the width-four sides.

Here are details that keep the corner accounting independent of any assumed state. On each low side the selected faces have all transverse coordinates $r$ in $[k,3n-5]$. Before adding $3t$ the width-one range is $[-1,2]$ and the width-four pair of patches is in $[1,8]$. On a high side the width-two range in $3n-r$ before adding $3t$ is contained in $[-1,6]$, so $r\in[k,3n-5]$ again. The same checks hold after exchanging the axes. Thus the four sets of faces are disjoint. An outward crossing edge meets the exterior star as in the straight strip. An inward crossing edge meets a retained core star, since the third vertex on the other face changes transverse coordinate by at most two, and its coordinate must be $1\bmod3$. For all other edges the neighboring strip face stays outside the retained stars. In fact across a noncrossing edge the adjacent face still lies strictly between the bounding columns, and the transverse coordinates of all its vertices remain strictly between $0$ and $3n$. This verifies the local restrictions used on the selected patches.

For the narrow droplet the selected faces account for $12T$. Each of the remaining 54 faces costs at least $-\lambda/3$ after its chemical term, by the face spectrum. The diagonal allowance left from resetting the bulk on these faces is nonnegative. The two chains each lose at most $0.322$ at their ends. Hence the lower bound beyond the bulk and $Z$ is
$$
 2(0.1265/3+0.0002)(n-6)-54(0.1265/3)-2(0.322)
 \ \ge\ 0.084n-3.5 .
$$

For the wider droplet the total assigned weight is $24T$, with no face assigned more than one by (8). The remaining weight is 96. At the ends of the two glide sums, the four uncanceled adjustments cost at most $4\|P\|$. The lower bound is therefore
$$
 2(0.003+0.010)(n-6)-96(0.13/3)-4(0.439945)
 \ \ge\ 0.026n-6.08 .
$$
All transfers into corners are included, and the argument never measures the occupation of a spin.

## Integer replay

From the repository root, with Bash, Python 3.10 or newer, NumPy, SciPy and a C++17 compiler, run

```sh
bash research/interfaces/run.sh
```

[Reference output](replay.log). The checks require about 1 GB of available memory. The [integer geometry checks](checks.py) additionally test the patch placements and charges on sample droplets. The geometry proof for arbitrary side lengths and all sums of local bounds require analytic review. The spectral program checks precisely the finite blocks of (8).

[The Python program](walls.py) constructs the integer numerator $B$ over $3\,000\,000$ of the desired positive difference. All entries are assembled from at most twelve faces with counts at most three and 156 price terms, each price numerator below $75\,000$ in magnitude. These sums and the constant fit signed 32-bit integers. A floating Cholesky factor proposes a lower triangular matrix $G$ in units of $1/300\,000\,000$. [The C++ check](gram.cpp) uses only integer arithmetic to verify positive strict diagonal dominance of
$$
 30\,000\,000\,000 B-GG^{\mathsf T}.
$$
The row norm squares are checked below $2^{60}$, bounding every partial dot product by Cauchy–Schwarz. While checking that bound a single added square is at most $10^{18}$. Each scaled entry of $B$ is at most $6\cdot10^{17}$ in magnitude. Each residual entry is checked below $2^{49}$ before summing at most 6188 of them, so signed 64-bit arithmetic suffices. Failure of a proposal aborts the replay.
