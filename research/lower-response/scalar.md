# A scalar Schur bound fails at every mark count

Consider the plane crystal with one extra down spin and the Heisenberg saturation cost $H$ at unit exchange. Use [orthonormal ring and bridge words](../expanded-packet/README.md). The grade is the number of marked centers, with projections $P_j$. Each triangle preserves the mark of its own center and can change only the mark across its facing bridge. Thus distinct supports at equal grade have no matrix element and $H$ is block tridiagonal by grade.

For $t\ge1$ write $L=H_{\le t}$ and $D=H_{>t}$ for the two compressions and $C=P_{t+1}HP_t$. A natural test of $H\succeq E$ uses a scalar price $s$ for the entire crossing. It requires

$$
 L-E\succeq sP_t,\qquad
 |\langle y,Cx\rangle|^2\le s\|x\|^2\langle y,(D-E)y\rangle
 \quad (x\in P_t,\ y\in P_{>t}). \tag{1}
$$

Here $s\ge0$, and the tests may be made on finite sums. For $D-E$ strictly positive, the second condition says that the entire Schur correction $C^*(D-E)^{-1}C$ is bounded above by $sP_t$.

**Obstruction.** No $s$ works in (1) for any $t$ and any $E\ge0$. This holds on the plane and separately at every common momentum, even allowing $s$ to depend on $t$ and momentum. The failure already occurs at $E=0$. For all sufficiently large $t$, the necessary lower price exceeds $0.100t$ and the permitted upper price is below $0.095t$.

The proof compares different vectors on the two sides of (1). There is no contradiction with positivity of $H$ or with a positive one-excess gap. A matrix price could charge those vectors differently. This test permits the **exact** high-region operator and any coherent return, with no assumption about independently frozen spectators.

## Numerical sizes of the conflict at zero shift

All numbers in the table are exact outward bounds.

| $t$ | Price must be smaller than | Price must exceed |
|---:|---:|---:|
| 1 | 0.382 | 0.530 |
| 2 | 0.720 | 0.722384 |
| 3 | 0.721 | 0.739911 |
| 4 | 0.728 | 0.835849 |
| 5 | 0.757 | 1.078077 |
| 6 | 1.067 | 1.068244 |
| 7 | 1.074 | 1.274659 |
| 8 | 1.103 | 1.358766 |

It suffices to rule out $E=0$ by monotonicity. The finite inputs below have an [integer checker](scalar.py). The proof assembling them is analytic and outside Lean.

## Upper prices from fixed supports

Use singletons, edges, triangles and rhombi of the coarse triangular lattice. The triangle has vertices $0,(1,0),(0,1)$ and the rhombus adds $(1,1)$. Retain every internal bridge. Each listed trial has all its centers marked.

| Shape | Excess | Cost less than |
|---|---:|---:|
| Singleton | 1 | 0.382 |
| Edge | 1 | 0.720 |
| Edge | 0 | 0.339 |
| Triangle | 0 | 0.346 |
| Rhombus | 0 | 0.375 |

At $t=1,2$ use the corresponding positive-excess trial. For $t\ge3$, take the singleton and arbitrarily far separated neutral trials with a total of $t-1$ further marks. They have exactly the sum of their costs. This gives the upper price

$$
 U_t=0.382+\min_{4a+3b+2d=t-1}
      (0.375a+0.346b+0.339d)
$$

over nonnegative integers. Any feasible choice suffices. The script uses $b\le3$, $d\le2$. For $t\ge10$ one can take $d=0$, $0\le b\le3$ giving $U_t\le 0.09375t+0.4825$.

## Lower prices from coherent transitions

For $t\ge2$ use one charged region and $n$ neutral regions separated by large distances. In each region choose just two orthonormal states with respective mark counts 1 and 2. Their compressed matrices have entries

$$
 \begin{pmatrix}c_0 & \sqrt{p_0}\\ \sqrt{p_0} & d_0\end{pmatrix}
 \quad\text{and}\quad
 \begin{pmatrix}2 & \sqrt{\ell_0}\\ \sqrt{\ell_0} & h_0\end{pmatrix}.
$$

For the charge-one region we have $c_0<0.382$, $p_0>0.152$, $d_0<2.11$. Use either of two choices for all the neutral regions,

$$
 (\ell_0,h_0)\in (\ell,\infty)\times(0,h),\qquad
 (\ell,h)=(0.878,0.899)\ \text{or}\ (0.966,1.080).
$$

Here are the local constructions.

* The charged singleton has integer amplitude $11284,-29541,36515$ at two-particle cyclic separations $1,2,3$ respectively, then is normalized. Its two-mark partner is the normalized projection of its image under $H$ onto grade two. For the opening on one side the new ring is the alternating reference. The six sides have orthogonal supports and identical norms.
* The neutral singleton is the normalized uniform one-particle ring. It has energy 2. Its grade-two opening has norm 1, with six equal components. On each edge the normalized component $x$ has an empty original ring, the shared bridge occupied and the other ring in its alternating reference. Indeed the exchange from the two sites facing a bridge gives amplitude $1/\sqrt6$. For $B$ the direct two-mark edge compression, $\langle x,Bx\rangle=4/3$. Use $x-(B-4/3)x/j$ for $j=2$ or $4$, normalized and summed with equal weights over the six directions, with final norm one. This gives the two choices above.

In the neutral tensor product let $u_i$ be the normalized equal sum over all subsets of exactly $i$ two-mark choices. Keep the charged region in the one-mark state unless specified. The total grade is $1+n+i$. The diagonal is bounded above by $D_i$ and the squared coupling to $i+1$ below by $L_i$, where

$$
 D_i=2(n-i)+hi+0.382,\qquad L_i=\ell(n-i)(i+1).
$$

The factor $(n-i)(i+1)$ comes from counting all $n-i$ forward and $i+1$ backward choices with the two subset normalizations.

Choose $0\le b<n$ with $n+b=t-1$. Start at $u_b$ with the one-mark charge state. For the high test use the span of $u_{b+1}$ and, when present, $u_{b+2}$ with that same charge state. Also include $u_b$ with the two-mark charge state. The last vector has zero matrix elements with the preceding ones because both a neutral and the charged factor would have to change. The compression of $H$ to the product trials is a sum of regional operators. Optimizing the return on this two- or three-dimensional high space gives

$$
 s\ \ge\
 \frac{L_b}{D_{b+1}-L_{b+1}/D_{b+2}}
 +\frac{0.152}{2(n-b)+hb+2.11}. \tag{2}
$$

Omit the inner quotient when $n=b+1$. The inequality follows also by choosing a nonnegative coefficient on the first high vector, a negative coefficient on the second, and a nonnegative coefficient on the charged opening. The cross term in the high denominator then has favorable sign. Replacing diagonals by upper bounds and couplings by lower bounds is safe. The trial maximizing this simplified quotient has those signs and gives a strict lower bound since the coupling estimates are strict.

At $t=1$ start instead with a uniform two-particle singleton, and use its grade-two opening as the high trial. The squared opening norm divided by the energy of the normalized output exceeds $0.53$.

## Transfer to each momentum

The fixed-support upper trials have no overlap or cost entry with any nontrivial translate by grade and support preservation. The one-mark and two-mark vectors used for $t=1$ need one additional check. Opposite openings into the same dimer have the alternating reference on one ring and a one-particle vector orthogonal to that reference on the other. This orthogonality follows by summing the alternating signs after uniform two-particle lowering on adjacent sites. Thus opposite openings have zero inner product. Their cost entry vanishes as well since each triangle acts on just one ring and one bridge. The overlap of an opening with the image of a translated singleton also vanishes by the same orthogonality.

For $t\ge2$ the regions may be placed on a line with spacing greater than 20. Any nonzero norm or energy entry between a product and a translated product must match all regions to within a bounded distance. Each region has at least one mark, every mark is within one step of its designated center, and a transition can only add or remove a neighbor of a retained actor. The first and last regions therefore force a shift of at most three steps and all regions match themselves. The charged singleton fixes the translation whenever it is unchanged, since a triangle cannot move a singleton at fixed grade. If the charged factor changes, all neutral factors must overlap, including at least one neutral singleton since $n>b$ in the product with the charged opening. This again fixes the translation. If both charged factors are openings, the same neutral singleton fixes the shift unless the Hamiltonian acts on the last neutral singleton. In that case equal neutral counts and orthogonality of distinct grades force that factor to remain a singleton, which cannot move. Consequently all the indicated product matrices are unchanged in the common-translation fiber.

## All cutoffs and arithmetic

The script compares (2) with feasible upper prices for $2\le t\le200$ by exact fractions. Beyond that take $b=\lfloor (t-1)/3\rfloor$, $m=(t-1)/3$, and the first neutral choice. Already the first term without the inner return is bounded below by

$$
 \frac{0.878m^2}{2(m+1/3)+0.899(m+1)+0.382}.
$$

Indeed $n-b\ge m$, $b+1\ge m$ and $n-b-1\le m+1/3$. This exceeds $0.094t+0.49$ for $t\ge200$, by positive coefficients after clearing the denominator and shifting $t$ by 200. Its asymptotic slope exceeds $0.100$.

The checker builds the physical occupation matrices of twice the cost, adding squared triangle count to the diagonal and one per allowed exchange. The bit order is the six cyclic sites of each ring followed by the shared bridges in the listed edge order. On an actor with no incident occupied bridge and one ring particle, simultaneous projection to marked centers removes the alternating line. Each integer projection is scaled by six. The sparse eigensolver only proposes amplitudes, rounded and projected again by integers. The largest physical block has order 23,751. The $2H$ row sums are bounded by $54n$ for $n\le4$ centers. The intermediate vector entries before projection or action are bounded by $10^{12}$, so signed 64-bit multiplication and summation at these steps are safe. Scalar products use Python integers.

## Even configuration-dependent diagonal prices fail at one mark

There is a phase-sensitive version of the first test. Let $Z$ be any admissible Hermitian matrix price at $t=1$ and target $E\ge0$ in the sense of [the matrix inequalities](spread.md). In the two-particle ring masks form the two vectors
$$
 x=(3,8,10),\qquad z=(3,-8,10)
$$
where each entry is repeated on **every** mask of cyclic separation one, two or three respectively. Normalize both by $\sqrt{738}$. Their occupation probabilities agree. On the plane use one fixed ring. In a momentum fiber use that singleton profile with the prescribed translation phases.

The low test on $z$ gives $\langle z,Zz\rangle\le47/123-E$. The high test on $x$ gives $\langle x,Zx\rangle>0.6085$ already at zero shift using only adjacent dimers. Indeed the second Schur inequality implies that for every high trial $y$ the price must dominate $2\operatorname{Re}\langle y,Cx\rangle-\langle y,Dy\rangle$ by completing a scalar square. Distinct dimers have no direct matrix elements at fixed grade. For each bond, use the doubled dimer matrix $B$ and the two raw endpoint couplings $E_i$ of [the two-mark calculation](../matched-cutoffs/four/two_price.md). Write $U$ for the two columns $E_i x_{\rm raw}$. The [check](phases.py) proposes rational columns $Y$ approximating $B^{-1}U$. With the two endpoint amplitudes collected in $w$, use trial coordinates $Yw/\sqrt{6\cdot738}$. The factor six normalizes the extra reference. The contribution is
$$
 \frac{w^*(U^TY+Y^TU-Y^TBY)w}{12\cdot738}.
$$
The integer check bounds this below by $0.6085\,\|w\|^2/6$ strictly for nonzero $w$ by diagonal dominance. Each singleton occurs at six endpoints. This includes all relative phases of the two ends and proves the high test.

For every mask-diagonal $D_0$ the contributions of $D_0$ cancel between $x$ and $z$. Taking the difference gives
$$
 \|Z-D_0\|>\frac{0.6085-47/123+E}{2}>0.113+E/2.
$$
This is an operator norm separation from **all** diagonal prices at that cut. The scalar obstruction above also treats every higher cut.
