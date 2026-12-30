# Local retention, a false positive and its removal

The [compact mass estimate](retention.md) directly compares the unrestricted one-excess energy with a frozen square, with a second alternative on the large-diameter subspace. It only needs a tiny **relative** compact mass to exclude that alternative. The [energy fraction](energy.md) bounds a different quantity on free patches and supplies a quadratic test for the rejected part. Neither shows the necessary spatial mass is present at the desired scale.

At the Heisenberg point, a test for spatial retention can examine one square at a time, ignoring all distant marks. There is a problem with simply asking that the square contain positive excess and be surrounded by a clean collar. **Every finite collar thickness gives false positives in a translated zero-energy crystal.** We give a finite local correction, including an option that removes the response of every zero mode of a specified finite patch. No quantitative disk gap enters these constructions.

The result below is a sufficient test for a lower bound and a necessary condition on a putative low-energy state. The sign of the resulting sum of local operators still needs to be proved to get such a lower bound. This is research outside Lean.

## Local comparison

Use the [orthonormal ring basis](../matched-cutoffs/separation.md#model-and-operators) with exterior color zero. A square $B=[1,b]^2$ in coarse coordinates includes the six spins on each ring and every internal bridge. Let $a$ be any certified lower bound on the [frozen-bridge one-excess minimum](../critical-field/pressure.md#finite-boxes-and-main-conclusions) $A_b(1)$. Fix $0<\mu<a$. We give a test for $e_1\ge\mu$.

Use the collar $C=B_h\setminus B$ with $B_j=[1-j,b+j]^2$, $h\ge1$. The collar spins consist of the six spins on each collar ring and **all** bridges touching the collar, including those going into $B$ or out of $B_h$. Write $\Omega$ for the reference vector on these spins. Write $P$ for the core projection onto counts at least $b^2+1$. For any unit collar vector $\phi$ with exactly $|C|$ particles consider the number-preserving map
$$
 U=P\otimes|\Omega\rangle\langle\phi|,\qquad D=U^*U.
$$
It tests $\phi$ on input and puts the collar in the reference on output. In particular $U^*HU\succeq aD$. Indeed both rings and crossing bridges on the core boundary see the prescribed vacuum on the bridges. The energy of core actors alone is therefore at least $a$ by [monotonicity in particle number](../line-cuts/README.md#what-fits-between-the-cuts), while all remaining triangles are positive.

Let $H_0$ be the sum of all triangle costs touching the indicated core or collar spins. Define the local operator
$$
 K(U)=(a-\mu)D-U^* H_0 U+\tfrac12(DH_0+H_0D). \tag{1}
$$
Adding other positive triangle terms to $H_0$ does not change (1), since any omitted term commutes with $U,U^*$. For an exact normalized eigenvector of energy $\lambda$ on a sufficiently large compatible torus,
$$
 \langle K(U)\rangle
 =(a-\mu+\lambda)\langle D\rangle-\langle U^*HU\rangle
 \le(\lambda-\mu)\langle D\rangle .\tag{2}
$$
No assumption about the sign of the exterior charge or independence of the regions is required.

Consequently the following test is sufficient. Write $K_z$ for the coarse translates of (1), $R$ for total excess and take constants $\beta\ge0$, $\alpha>\mu\beta$. Verify on large compatible tori, at least on charge one,
$$
 \sum_z K_z+\beta H\ \succeq\ \alpha R .\tag{3}
$$
For example, a positive local decomposition after adding translated differences would suffice. For the charge-one ground state, (2) and (3) give $\lambda>\mu$. Passing to the limit by [fixed-excess convergence](../critical-field/second_order.md) gives $e_1\ge\mu$. One can sum several tests with different squares, input filters and certified $a$ values using nonnegative coefficients at the same $\mu$.

If instead $\lambda\le\mu$, equation (2) forces the local energy transfer
$$
 \operatorname{Re}\langle U\psi,(UH_0-H_0U)\psi\rangle
 \le -(a-\mu)\|U\psi\|^2 .
$$
This retains the signed amplitudes, and each test involves only one bounded neighborhood, independently of the overall support.

## Why a reference collar alone fails

For $\phi=\Omega$ let $F=U=D$. In a translated crystal $\chi$, say of color one, $p=\langle\chi,F\chi\rangle$ is strictly positive, independently of the torus size once the patch fits. Hence
$$
 \langle\chi,K(F)\chi\rangle\le-\mu p<0 .
$$
In particular (3) fails on the neutral sector. It **also fails at charge one**, even for arbitrarily large finite coefficients $\beta$.

To see $p>0$, use fine coordinates $(i-j,i+2j)$ for coarse site $(i,j)$. Index the shifted centers by adding the first fine unit step to each such site. The shifted center indexed by $(i,j)$ touches zero-color centers
$$
 (i,j),\quad (i+1,j),\quad (i+1,j-1).
$$
Begin with the occupied edge from each shifted center to its same-index zero center. For $j=1$ and $-h\le i\le0$, instead occupy the edge to $(i+1,1)$. Every collar ring has one particle, all bridges are empty, and the core gains one at $(1,1)$. The vacancy at $(-h,1)$ lies outside the collar.

Projection of these collar rings to the alternating lines cannot cancel this contribution. Fix all noncollar physical occupations to the indicated ones. Every contributing collar choice has one particle per collar ring and all these particles lie on edges joining colors zero and one. At either endpoint the directions to a fixed other color alternate around the hexagon, so the alternating mode has a constant sign on those three directions. The set of shifted rings contributing their particle to the collar is fixed by the other occupations. Thus all nonzero terms in this projection have the same sign. The resulting probability is positive and only the finitely many shifted rings meeting the test matter.

For the charge-one obstruction take an arbitrarily large color-one crystal on a torus and replace just one of its alternating rings by any normalized two-particle vector. Its energy is bounded uniformly by locality. Every far translate of (1) has the same strictly negative expectation as before, and only a bounded number of nearby translates change. This disproves (3).

There is a related obstruction even in the plane with **fixed exterior color zero**. Replace a square of side $L$ by a translated crystal with a vacant boundary and restore charge one with $O(L)$ distant doubly occupied original rings, as in [the island construction](../critical-field/square_root.md#the-power-is-sharp). The total energy is $O(L)$, while $\sum_z\langle K_z\rangle\le-cL^2+O(L)$ for a fixed $c>0$. Interior translates contribute the negative constant and the unmodified exterior gives zero. For any fixed finite charge-one trial, mixing this island with weight $L^{-3/2}$ changes its energy by $o(1)$ while driving the summed local test to $-\infty$. Choosing $L$ sufficiently large successively gives such a **minimizing sequence of mixtures**. This does not assert the same failure on ground eigenvectors in a selected phase.

## Removing both translated responses at low cost

For each shifted color $s=1,2$, put $k$ complete rings of that color on collar spins. Use disjoint spins across both lists. For example if $h\ge2$ and $b\ge 2k+2$, use color one at indices $(-1,j)$, $2\le j\le k+1$, and color two at $(-1,j)$, $k+2\le j\le2k+1$. For color two add the second fine unit step, giving zero-color neighbors $(i,j),(i+1,j),(i,j+1)$. Each chosen ring has all its zero-color neighbors in the collar and its remaining three spins are bridges between those neighbors. The two lists use disjoint rows of zero-color neighbors.

Let $D_s$ project onto the product of alternating modes on the $k$ indicated rings. With $Q=(I-D_1)(I-D_2)$ choose
$$
 \phi=Q\Omega/\sqrt{p_0},\qquad p_0=\langle\Omega,Q\Omega\rangle\ge1-2^{1-k}.
$$
Indeed on each list the shifted alternating product has squared norm $2^{-k}$ after all its bridge spins are required to be empty. This bounds $\|D_s\Omega\|^2$, even though the original ring sites may be entangled. Use $k\ge2$ to ensure $p_0>0$. Each $D_s$ preserves particle number. Therefore
$$
 \|U-F\|^2=2-2\sqrt{p_0}\le2^{2-k}.
$$
The new $U$ kills the two translated crystals exactly, and $P$ kills the original one. Thus $K(U)$ annihilates all three crystals. This removes the preceding obstruction to (3). A [stronger filter](rays.md) kills the **entire** local zero space on a finite patch, at the expense of a thicker collar.

Run `python3 -B research/filtered-windows/check.py` for the geometry, small projection example and scalar checks.

## Simultaneous form without a box energy

There is a stronger necessary condition for a low eigenstate. It removes the need to supply a box eigenvalue in this version of the test. Let $X$ be any finite set of spins, $H_X$ all triangle costs touching it, and $\rho=|\psi\rangle\langle\psi|$. Put
$$
 \rho_X=\operatorname{Tr}_{X^c}\rho,\qquad
 B_X=\operatorname{Tr}_{X^c}(H_X\rho).
$$
Although the product inside this second trace need not be Hermitian, an eigenstate of energy $\lambda$ satisfies
$$
 B_X=B_X^*\ \preceq\ \lambda \rho_X .
$$
Indeed $\lambda\rho_X-B_X$ is the partial trace of $(H-H_X)\rho$. The positive operator $H-H_X$ acts wholly outside $X$, so its square root can be moved around that trace to give a positive matrix. Only the spins in $X$ and the triangles touching $X$ are needed to evaluate this constraint at a trial threshold.

Taking the Hermitian part gives a scalar test. Keep the stationarity condition $B_X=B_X^*$ separately. For every $D\succeq0$ on $X$ put
$$
 K'(D)=\tfrac12(DH_X+H_X D)-\mu D .
$$
Then $\langle K'(D)\rangle\le(\lambda-\mu)\langle D\rangle$ simultaneously. All off-diagonal entries of the matrix condition matter. For $D=U^*U$ on the core and collar, $K'(D)-K(U)=U^*H_X U-aD\succeq0$ by the same core comparison. The signed test (3) may therefore use $K'(D)$ alone, or nonnegative combinations of these operators, without computing $a$. On a translated crystal the uncorrected choice $D=F$ still gives $-\mu p$, so the same obstruction applies. Both corrections annihilate the respective zero states also for $K'(D)$. The matrix condition is necessary for low energy. The existence of compatible reduced densities alone would not be sufficient for a low-energy state.
