# A charged wall with coherent boundary rings

Consider the color-changing wall with ring centers at $s=0,4$ from [the interface analysis](../interfaces/README.md). We allow both rows of boundary rings to exchange particles with **every original crossing spin** at the physical hopping strength. The rings can fluctuate between empty, singly occupied, doubly occupied and higher sectors. The bridges leading one row deeper into both crystals can fluctuate too.

We obtain a positive cost per period relative to the reset bulk when hopping through the bridges parallel to the wall and hopping into the deeper crystal give no net gain. More generally we give two inequalities on the full Hilbert space, including an occupation bound when those parallel bridges are coherent too. They apply to periodic straight walls and closed triangular droplets. The two remaining hopping processes can still lower the energy. The result does not decide whether a completely unrestricted wall competes with the one-excess threshold.

The key check involves **43 spins**. The reduced operator for a single patch has a verified trial below $-0.012$ at occupation three. Two consecutive patches cannot both take full advantage of their lowest modes because they share the middle spin between them. The proof compresses this compatibility test to two matrices of order 128, together with local matrices of order at most 2,184.

This is a computer-assisted research argument outside Lean. All decimal constants in the proof are exact. Development used AI assistance.

## Two inequalities

Use the spin-$1/2$ kagome Heisenberg model at exchange one and the [bulk conventions](../critical-field/pressure.md) for saturation cost $H$, excess $R$ relative to the $7/9$ crystal, and width $0<W\le e_1<0.1261$, where $e_1$ is the one-excess infimum. Use physical spins on fine triangular edges, with $s=x-y$, $r=x+2y$. The cyclic steps are
$$
 (2,-1),\ (1,1),\ (-1,2),\ (-2,1),\ (-1,-1),\ (1,-2).
$$
The color is $s\bmod 3=r\bmod 3$. The six faces meeting a center form a star. Each color tiles all faces by stars. Its nearest-center steps are $(3,0),(0,3),(3,-3)$ and their negatives.

For a straight wall, retain as bulk $B$ the color-zero stars at $s\le-3$ and color-one stars at $s\ge7$. Thus the two rows at $s=0,4$ now **belong to the wall**. Use periodic ends of length $T\ge3$ in units of $(0,3)$ or work locally with a compatible embedding. For each period $t$ pair the boundary centers
$$
 L_t=(0,3t),\qquad R_t=(4,3t-2).
$$
The twelve faces of these stars and two faces between the stars give fourteen active faces per period. In the width convention of the earlier argument this is a seven-column strip.

Write $I$ for the crossing spins between the new bulk and the active faces. Let $H_B,R_B$ use all bulk faces with these spins reset to vacuum. Each face of occupation $j$ carries excess $j/2-1/6$. Let $K_I$ be the sum of exchanges $X/2$ on bulk faces involving $I$, where $X$ interchanges $10$ and $01$. The original crossings, between the boundary rings and the middle faces, do not appear in $K_I$.

Let $P$ consist of the bridges between successive $L$ stars and between successive $R$ stars. Write $N_P$ for their total occupation and $K_P$ for all exchanges $X/2$ involving them. Set
$$
 \lambda=0.1265,\qquad \delta=0.00125,\qquad \beta=4.1265.
$$
Then
$$
 \boxed{\ H-\lambda R\ \succeq\ H_B-\lambda R_B+K_I+Z+\tau\mathbf1\ } \tag{1}
$$
holds with **either** of the two choices
$$
 Z=K_P+(1-\lambda)N_P,\qquad Z=-\beta N_P.
$$
For the periodic wall $\tau=\delta T$. This is a local difference of operators. There is no translation assumption on the state. The shifted bulk itself need not be positive at $\lambda$.

For instance, suppose $\langle K_I\rangle\ge -o(T)$. To have $\langle H-\lambda R-(H_B-\lambda R_B)\rangle\le o(T)$ both of the following are necessary as $T$ increases.
$$
 \langle N_P\rangle\ge \frac5{16506}T-o(T),\qquad
 -\langle K_P\rangle\ge 0.8735\langle N_P\rangle+0.00125T-o(T).
$$
These follow by taking each choice of $Z$ in (1). They give two observables to test for a wall with unrestricted parallel transfer.

### Triangular droplet

Take $n\ge8$ integral and $u=3n-s-r$. For the reset bulk use

* exterior color-zero centers with $\min(s,r,u)\le-3$,
* core color-one centers with $\min(s,r,u)\ge7$.

Use the paired stars above at $4\le t\le n-4$ and on the two cyclic rotations of $(s,r,u)$. Include in $P$ all bridges parallel to the side incident to these stars, including those at the two ends of each segment. All crossings of the reset bulk, including the corners, belong to $I$. Then (1) holds with
$$
 \boxed{\ \tau=0.00375n-9.1775.\ } \tag{2}
$$
The three sides have the same relative color shift.

### Consequences

For a guarded finite disturbance in the plane, let $E,m,b,k_I,k_P,p$ denote the expectations of $H,R,R_B,K_I,K_P,N_P$, with $m>0$. For $0\le\nu\le\lambda$, (1) gives
$$
 E-\nu m\ \ge\ \langle H_B-\nu R_B\rangle +k_I+
 \frac{\nu}{\lambda}\tau+
 \max\left\{ k_P+(1-\nu)p,\ -\frac{\nu}{\lambda}\beta p\right\}. \tag{3}
$$
Indeed $H-H_B-K_I\succeq0$ by face positivity and the nonnegative diagonal change on the bulk faces. Also $H-H_B-K_I-K_P\succeq N_P$ by resetting the parallel bridges on the active faces. Interpolate each inequality with the corresponding version of (1), then take the better expectation bound.

Each reset bulk part obeys $H_j\succeq W R_j$ on these tests. Extend it by the crystal of its own color across its empty cut and resolve charges, as in [the droplet comparison](../interfaces/README.md). This works for reduced states with arbitrary entanglement across the cuts.

At $\nu=\lambda$, if $b\le0$, $k_I\ge-o(n)$ and either $k_P\ge-o(n)$ or $p=o(n)$, the cost exceeds $e_1m$ for large $n$.

With arbitrary bulk charge and $m=O(n)$, approaching $W$ in ratio forces
$$
 -k_I+\min\left\{-k_P-(1-W)p,\ \frac{W}{\lambda}\beta p\right\}
 \ \ge\ \frac{W}{\lambda}\tau-o(n).
$$
In particular, if $k_I\ge-o(n)$ then both $p\ge\tau/\beta-o(n)$ and $-k_P\ge(1-W)p+(W/\lambda)\tau-o(n)$ are necessary. An extensive gain through the original crossing spins alone cannot achieve this.

At $\nu=E/m\le e_1$, under the two conditions $k_I\ge-o(n)$ and either $k_P\ge-o(n)$ or $p=o(n)$, but with unrestricted $b$, some reset bulk part must beat the whole droplet's ratio for large $n$. Otherwise (3) is strictly positive. In that part a positive charge sector also beats the ratio, since nonpositive charges have nonnegative relative cost.

## From the physical couplings to a patch

Write $b_i$ for the hard-core removal operator and $n_i=b_i^*b_i$. On a face $f$ the cost is
$$
 h_f=\tfrac12\Big(\sum_{i\in f}b_i\Big)^*\Big(\sum_{i\in f}b_i\Big)
       +\sum_{i<j\in f} n_i n_j .
$$
It has diagonal $j^2/2$ and exchange entries $1/2$. If a site $a$ is reset to vacuum, write $h_f^0$ for the remaining operator tensored with identity there. For any $z>0$,
$$
 h_f+z n_a\ \succeq\ \frac{z}{z+1/2}\ h_f^0 . \tag{4}
$$
Complete the square in $b_a$ and keep the nonnegative density terms on the remaining sites.

On a bulk face the difference from resetting a crossing, after subtracting $K_I$, contributes at least $(1-\lambda)n_i/2$ for $i\in I$. Use that allowance on the corresponding active face. For the first version of (1), subtract $K_P$ and $(1-\lambda)N_P$. This leaves at least the active strip with $P$ reset. On the faces touching $P$ we may decrease its reset cost coefficient to $0.8$ by positivity. For the second version, add $\beta N_P$ instead. On each incident face, after paying $\lambda n_i/2$ for its parallel bridge, there is a penalty $(\beta-\lambda)n_i/2=2n_i$. Equation (4) gives exactly the same factor $0.8$. In either case the chemical term on the other sites keeps its full coefficient. At the ends, use the same reduction on each face incident to a parallel bridge, including any unselected face.

### Sites and faces

A patch $A_t$ contains the twelve star faces at $L_t,R_t$ and two middle faces. The latter have common vertex $(2,3t-1)$ and other vertices
$$
 (1,3t+1-3b),\qquad (3,3t-3b),\qquad b=0,1.
$$
Their two central spins are the edges between these other vertices. The $b=0$ spin is the $b=1$ spin of patch $t+1$. Each middle face also touches one original crossing to either side. The specified faces exhaust the strip, as can be seen by tiling up to $s=0$ and from $s=4$ and listing the two remaining faces per period.

After removing $P$ the labels in [the checker](proof.py) are as follows. For side $d=0,1$ and end $b=0,1$ put $v_j=6d+((1-2b)j\bmod6)$ for $0\le j\le3$. On the left, index zero is the edge pointing from the center to $(2,3t-1)$, and the cyclic order is the fine step list above. On the right use that list reflected by $(s',r')\mapsto(-s',s'+r')$ in step coordinates. Define
$$
 D_{db}=12+2d+b,\qquad C_b=16+b,\qquad I_{db}=18+2d+b.
$$
The face sites and cost weights are

| Faces | Sites | Weight |
|---|---|---:|
| Four toward the middle | $v_0,v_1,D_{db}$ | 1 |
| Four with a parallel bridge removed | $v_1,v_2$ | 0.8 |
| Four toward the deeper crystal | $v_2,v_3,I_{db}$ | 1 |
| Two middle faces | $D_{0b},D_{1b},C_b$ | 1 |

Thus on 22 sites the operator is
$$
 A_t=\sum_f\left[w_f h_f-\lambda(j_f/2-1/6)\right]
       +\frac{1-\lambda}{2}\sum_{d,b} n_{I_{db}}, \tag{5}
$$
with $j_f$ counting the listed sites. Consecutive patches share only the indicated central spin. We prove
$$
 A_t+A_{t+1}\succeq2\delta\mathbf1,
 \qquad A_t\succeq (2\delta-0.1)\mathbf1. \tag{6}
$$
On a periodic wall sum the first bound with weight $1/2$. For $T$ consecutive patches with open ends use half of each pair bound and half of each endpoint bound, obtaining $(T+1)\delta-0.1$. This also holds for $T=1$.

## The 43-spin test

Put $a=0.1$. The first check is
$$
 A-a\mathbf1+FF^*\succ0, \tag{7}
$$
where $A$ denotes one patch and $F$ has eight columns supported in occupations two through four. The columns are real. They are proposed from low eigenvectors and rounded to millionths. They need not be exact eigenvectors.

### Occupations five and above

Apply (4) at each $I_{db}$. The allowance in (5) less its chemical charge on the active face is $0.5-\lambda=0.3735$. Use $0.3$ in (4) and retain $0.0735$. Hence
$$
 A\succeq B_0+0.0735\sum n_{I_{db}},
$$
where $B_0$ uses eighteen sites, with $I_{db}$ deleted and cost weight $0.375$ on the corresponding four two-site faces. Keep all fourteen reference contributions. Write $c=14\lambda/6$. The checker establishes the following lower bounds for $B_0$ at occupation $q$.

| $q$ | 3 | 4 | 5 |
|---:|---:|---:|---:|
| Lower bound | $-0.020$ | $0.040$ | $0.185$ |

For $q\le2$ use $B_0\succeq c-2\lambda$. If the total occupation is at least five and $q<5$, the remaining sites carry at least $5-q$ particles. These bounds give $A\succ a\mathbf1$.

For $5\le q\le8$, $B_0\succeq c+(q/5)(0.185-c)>a$. In fact $B_0-c=U+V$ consists of one-particle terms and nonnegative density interactions. On occupation $q$, summing $b_i^*(U+V)b_i$ gives $(q-1)U+(q-2)V$, by removing a spectator for each hop or diagonal term. Thus a bound $B_0-c\succeq d$ at $q-1$ propagates to $qd/(q-1)$ at $q$.

For $q\ge9$ the sum of the face counts is at least $2q-2$, because only the two central sites are counted once. The face spectrum gives $h_f\succeq3(j_f-1)/2$ also on reset faces. Since $h_f\succeq0$ and all weights are at least $0.375$,
$$
 B_0\succeq0.375\cdot\tfrac32(2q-16)-\lambda q+c>a .
$$
This proves the high-occupation part of (7). The vacuum is immediate.

### Local blocks and overlap

The two involutions interchanging sides and interchanging ends commute. The checker forms the four character spaces using disjoint signed orbit sums. For a character nontrivial on an orbit stabilizer, that orbit contributes zero. Otherwise use one signed vector on the orbit with entries $\pm1$. If $J$ collects those vectors then $J^*J$ is the diagonal matrix of orbit sizes. Both $A$ and $B_0$ preserve the character spaces. Each proposed column is a signed orbit combination $J y$. The matrix tested for (7) in that space is
$$
 J^*(A-a\mathbf1)J+(J^*J)YY^*(J^*J),
$$
where $Y$ consists of the proposed coefficients in that space. All occupation blocks one through four are checked for $A$, and the indicated blocks for $B_0$.

Identify two consecutive patches by reflecting one so that their shared spin is site 16 on each. Tensor each $F$ with identity on the opposite private spins, giving maps $F_L,F_R$. By (7), to prove (6) it suffices to bound the squared norm of the concatenation $[F_L\ F_R]$ by $2(a-\delta)$. Indeed that also bounds $\|F\|^2$ for the endpoint estimate.

Write $F_i(v,s)$ for column $i$ at private word $v$ and shared bit $s$. The two diagonal blocks of the concatenation's Gram matrix are $F^*F\otimes\mathbf1$. Its off-diagonal block is symmetric, with entries
$$
 C_{iv,jw}=\sum_s F_j(v,s) F_i(w,s).
$$
Let $Q_{v,(i,s)}=F_i(v,s)$ and let $S$ interchange $i,j$ on triples $(i,j,s)$. Then $C=(\mathbf1\otimes Q)S(\mathbf1\otimes Q)^*$. Put
$$
 T=2(a-\delta)\mathbf1-F^*F,\qquad
 G=Q^*Q+10^{-4}\mathbf1.
$$
The last two integer tests are
$$
 T\otimes G\ \pm\ (\mathbf1\otimes G)S(\mathbf1\otimes G)\ \succ0. \tag{8}
$$
To see sufficiency append rows $0.01\mathbf1$ to $Q$ to get $Q'$ of full column rank with Gram $G$. Keep $T$ unchanged. Adding the two tests gives $T\succ0$. On the range of $\mathbf1\otimes Q'$, (8) is the pullback of $T\otimes\mathbf1\pm(\mathbf1\otimes Q')S(\mathbf1\otimes Q')^*$. On its orthogonal complement only the positive first term acts. Compress to the original private space to obtain $T\otimes\mathbf1\pm C\succ0$. These are the symmetric and antisymmetric tests on the two Gram blocks. This proves (6) with no independence assumption on the shared spin.

## Corner count and geometry

Cyclic permutation of $(s,r,u)$ preserves the fine steps. The exterior hole and core contain $\binom{n+2}{2}$ and $\binom{n-5}{2}$ stars of their respective colors, by counting nonnegative triples summing to $n$ and $n-7$. The core is strictly within the hole. Thus the active region has $42(n-2)$ faces.

For $4\le t\le n-4$, the selected centers satisfy $r,u\ge10$. The selected faces have $s\le6$ and $r,u\ge8$. Consequently the three sides use disjoint sets of faces. The deeper neighbors of $L_t$ have $s=-3$ with $r=3t,3t+3$, and those of $R_t$ have $s=7$ with $r=3t-2,3t-5$. They are in the indicated reset bulks. The two neighbors along each row remain active even at the ends. Each central spin meets another middle face, also active. This checks all the local cuts. Each outer edge of a bulk star is its only possible crossing on the corresponding face.

There are $T=n-7$ patches per side. The $42(n-2)-42T=210$ remaining faces cost at least $-\lambda/3$ each after their chemical terms. This follows from the four face minima $0,0,1.5,4.5$, also valid as lower bounds after resetting a parallel bridge. On an unselected face with a parallel bridge the cost coefficient can be as low as $0.8$, which still gives the same lower bound by checking each count. All unused crossing allowances are nonnegative. Hence the total bound is $3[(T+1)\delta-0.1]-210\lambda/3$, giving (2).

## Replay and integer checks

Run from the repository root with Bash, Python 3.10 or newer, NumPy, SciPy and a C++17 compiler.

    bash research/coupled-walls/run.sh

[Reference output](replay.log). [Geometry checks](geometry.py) independently construct the edges and faces for five triangle sizes. They supplement the counting argument. [The spectral check](proof.py) uses floating point for proposals only.

* Local matrices are constructed in units $1/12000$. The numerator of each diagonal is bounded by fourteen face contributions with counts at most three, the reference constant and four bridge allowances. Each signed basis vector has support at most four. These bounds fit signed 64-bit arithmetic before the explicit $600000$ check. Integer coefficients of each column in the orbit basis have magnitude at most $500000$, multiplied by orbit sizes at most four in the local Gram product. There are at most eight columns. The numerator $M$ of the tested matrix over $3\cdot10^{12}$ therefore fits signed 64 bits. For the separate negative trial check one column is multiplied by the local occupation matrix in units of $1/12000$. The absolute row sum of this matrix is below $2\cdot10^6$ by the same face count. The final dot product uses Python integers.
* [The C++ verifier](verify.cpp) checks strict diagonal dominance with positive diagonal for $12288M-LL^*$, where $L$ is a proposed integer lower triangular factor at scale $192000000$. It checks $|M_{ij}|<2^{47}$ and row norm squares below $2^{61}$. Adding a single signed 32-bit square while checking the latter is safe. Cauchy–Schwarz bounds all partial dot products by $2^{61}$. Residual entries are checked below $2^{49}$ in magnitude before accumulating at most 2,600 of them.
* The column norms used for $Q^*Q$ are checked with Python integers before signed 64-bit dot products. The remaining products in (8) and the final strict diagonal dominance checks use arbitrary-precision integers. For these two tests the matrix denominator is $10^{24}$ and the proposed triangular factor scale is $10^{11}$.

The finite checks establish the displayed matrix inequalities. The use of the physical face decomposition, compression, and summation over walls and corners requires analytic review.
