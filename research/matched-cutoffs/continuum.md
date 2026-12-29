# The separated threshold at three total marks

Work in the common translation fiber of total momentum $k$ at the Heisenberg point. Let $H_{\le3}^{(2)}(k)$ compress the excess-two Hamiltonian to all product words with at most three marked centers. Use the coarse lattice, alternating reference and doubled triangle cost of the expanded packet. At **every** $k$,

$$
 0.55214948525476 < \lambda_3
 = \inf \sigma_{\mathrm{ess}}\bigl(H_{\le3}^{(2)}(k)\bigr)
 < 0.55214948525477 .
$$

The same $\lambda_3$ is the bottom of the separated channel with charges $(1,1)$ at this cutoff. It is independent of momentum. The threshold has compactly supported eigenvectors of infinite multiplicity in relative coordinates. This is a statement about the specified compression. Allowing more marks changes the comparison.

Run `OPENBLAS_NUM_THREADS=1 python3 -B continuum.py` in this directory with NumPy and SciPy on a 64-bit system. Leave Python assertions enabled. The proof below uses floating point for proposals and integer arithmetic for acceptance. These are computer-assisted results outside Lean.

## Which states remain at infinity?

The occupation-$j$ triangle contributes $j^2$ on the diagonal of $2H$ and unit exchanges between unlike sites. The ring at a center and its six incident bridges form a star. Its six local triangle terms annihilate the unmarked subspace at that center. Indeed, an alternating ring with empty bridges gives cancellation on each side. Self-adjointness prevents a nonzero local matrix element from making its own acting center unmarked. A single exchange can change one bridge and thereby add or remove only its opposite endpoint. Thus the block preserving the number of marks also preserves the support. On $m$ marks, the rings and occupied bridges together carry $m+2$ particles.

Omit supports of lattice diameter less than four. There are finitely many such words modulo common translation, so the omission is a finite-rank change up to adding a finite-dimensional summand. The bottom of the essential spectrum is unchanged. The remaining supports consist of

- two isolated centers at distance at least four,
- a nearest-neighbor pair (a dimer) and one isolated spectator,
- three isolated centers.

For the middle case at least one endpoint is at distance at least four from the spectator and the other is at distance at least three. Every two-center support has all six possible extensions at either center. A dimer with spectator can return only by closing its internal bridge. A forbidden parent of diameter less than four is assigned zero. Three isolated centers cannot couple to any other support. These observations account for all fragmented states, including configurations in which one or more excesses are nonpositive.

## Matrices and normalization

The columns of a marked ring with $t$ particles are the computational masks when $t\ne1$. At $t=1$ use the five nonreference columns of `V1` in `rings.py`, also allowing its first column $v=(1,-1,1,-1,1,-1)^T$ if the ring has an occupied incident bridge. All columns are orthogonal. An unmarked ring has unit state $v/\sqrt6$.

Write $(A_t,d_t)$ for the form of $2H$ and its diagonal norm matrix on one isolated ring, and $(B_j,b_j)$ for the same objects on a dimer with $j$ particles in total. In `rings.py` the norm matrices are stored as diagonal vectors. Each dimer has a facing side 0 on its first ring and 3 on its second, after rotation. For bridge occupancy $m=0,1$, include every pair of ring counts summing to $j-m$. Relative to empty bridges, occupancy one adds $1+2r$ to the diagonal at each endpoint with $r$ particles on the facing side. Off-diagonal bridge changes are given by the sum of the two facing site lowerings and its transpose.

For $j=t+1$ write $(E_0,E_1)$ for the two opening maps in form coordinates. Each replaces the distant unmarked endpoint of the opened bridge by $v$ and lowers the acting ring on its facing side. The true coupling of $2H$ is $E_i/\sqrt6$. A spectator always contributes its full norm matrix to such a coupling. Each site may serve as either endpoint. Its complex momentum phases can be absorbed into its input on each incidence.

## Excluding the other channels

Consider the doubled shifted matrix $2(H-sI)$ at $s=0.553$. For two isolated marks the two ring counts are $t$ and $4-t$. A dimer grown from $t$ has $t+1$ particles. The following are verified bounds on the isolated energy and the energy after paying all six opening costs at an isolated site. The table uses units of $H$.

| Ring count $t$ | Initial floor $a_t$ | Restored floor $c_t$ |
|---|---:|---:|
| 0 | 0 | −0.010 |
| 1 | 0.499 | 0.250 |
| 2 | 0.381 | 0.265 |
| 3 | 1.690 | 1.190 |
| 4 | 4.380 | 3.750 |
| 5 | 1 | unused |

For $t=2$ the restored floor improves to $0.300$ on the complement of the dihedral invariant space $V$. Its three basis columns are the sums of all masks of each cyclic separation $1,2,3$. With $P$ the orthogonal projection to $V$, the bound is the single operator inequality $0.265I+0.035(I-P)$.

Here is how the costs work. In the dimer-plus-spectator diagonal block replace the spectator by its floor $a_{4-t}$. The function `debit` verifies that two proposed cost matrices $P_0,P_1$ satisfy

$$
 \begin{pmatrix}
 B_{t+1}-2(s-a_{4-t}) b_{t+1}& E_0 & E_1\\
 E_0^T&6P_0&0\\
 E_1^T&0&6P_1
 \end{pmatrix} \succ 0 .
$$

Rescale the two inputs by $1/\sqrt6$ and tensor with the spectator norm. Each dimer then costs the two endpoint forms $P_i$ on its possible parents, jointly allowing their interference. The test also proves uniform positivity of the dimer diagonal blocks. For the three positive edge directions rotate the entire template by $0,1,2$ steps. An isolated site is the first endpoint once and second endpoint once for each orientation. Subtract these six rotated costs from $A_t$. The resulting doubled form dominates $2c_t d_t$ with the stated improvement for pairs. The reference changes only by a sign under rotation, which does not affect the cost. `rot` implements the coordinate pullback, including a common factor 12 to clear denominators.

The restored sums for counts $(0,4)$ and $(1,3)$ exceed $s$, as does the lower bound on $(V\otimes V)^\perp$ for counts $(2,2)$. A dimer with zero particles has no opening source and its spectator alone costs more than one. Three isolated rings have counts summing to five and all possible sums of initial floors exceed $s$. Thus after eliminating the dimer blocks, only $V\otimes V$ at the two isolated marks needs further study. The bound on its complement holds equally at all lower shifts by the variational definition of the Schur form.

## Why the nine central coordinates decouple

On either ring of a fixed dimer reflect its six sites through the midpoints of the facing and opposite sides. This preserves the ring, the facing side, the lowering sum and the marked-ring constraint. Consequently the dimer Hamiltonian and its shifted inverse commute with the two **independent** endpoint reflections. On the alternating column $v$ the facing reflection has sign minus.

For input in $V$, opening from the left produces a vector even under reflection at the left and odd at the right. Any opening from the right has odd parity on the left, regardless of its input. The two are orthogonal even after applying the full dimer inverse with the spectator present. The same applies with left and right exchanged. It follows that an input in $V\otimes V$ has no Schur transfer to another pair of centers, at any momentum.

Returns to the same endpoint have canceling phases. Summed over all six directions, the return operator commutes with the dihedral group at the original actor, by simultaneous relabeling of the extended ring pair and the direction. The spectator interacts only by its own isolated ring form, which preserves $V$. The sum therefore preserves $V\otimes V$. This proves exact reduction of the isolated-pair Schur operator at every shift up to $0.553$, even at the boundary of the exterior. No symmetry is imposed on trial states for the lower bound.

## The finite eigenvalue defining the threshold

Also use $V$ to denote the $15\times3$ matrix of the invariant columns above. Define

$$
 W=V^T A_2 V,\qquad g=V^TV=\operatorname{diag}(6,6,3),\qquad
 X=W\otimes g+g\otimes W,\qquad D=g\otimes g ,
$$
$$
 T=B_3\otimes g+b_3\otimes W,\qquad
 G=b_3\otimes g,\qquad C=(E_0 V)\otimes g .
$$

Here $E_0$ opens a two-particle ring. Let $J$ interchange the two central factors. For the six directions the compressed same-endpoint returns are identical by rotation. Their sum cancels the $1/6$ from the two coupling normalizations. The second actor gives the same contribution conjugated by $J$. Thus the Schur matrix at each central pair is exactly

$$
 S(s)=X-2sD-M(s)-J^TM(s)J,\qquad
 M(s)=C^T(T-2sG)^{-1}C .
$$

The dimer floor $B_3\succeq 1.4 b_3$ and $a_2=0.381$ imply $T-2sG\succeq I$ for $s\le0.553$. The function `center` proves $S(s)$ positive at the lower endpoint and detects a negative direction at the upper endpoint. Since $D$ is positive definite and $M(s)$ is increasing in the form order, the least eigenvalue of $S(s)$ is strictly decreasing. Define $\lambda_3$ by its unique zero in the stated interval.

Elimination is valid as an operator identity because the dimer diagonal blocks at this shift have a uniform positive floor and the opening operators are bounded. Thus the exterior has no spectrum below $\lambda_3$. At the zero choose a nonzero central kernel vector on just one pair of distant marks. The minimizing dimer amplitudes extend it to a kernel vector of the shifted exterior operator. They involve only the twelve one-step extensions. Translating the relative separation sufficiently far yields infinitely many disjoint clusters of such supports. If the pair distance is at least six, none of those supports can couple to the omitted region, so the kernel vectors also work directly in the full fiber. This proves the asserted essential threshold. These vectors use only two excess-one regions with at most three marks in total. The lower bound also covered every other fragmentation.

## Integer acceptance

For the large positive matrices `gram` uses a rounded Cholesky factor $L$ as a proposal. It checks that $2^{30}B-LL^T$ is strictly diagonally dominant with positive diagonal, where $B$ here is the scaled integer matrix under test. The candidate prices have denominator $10^6$. The order is at most 1287. Before the Gram test the local entries fit signed 64-bit integers by the checked price bound, the dimensions and the small ring data. The test verifies that each row of $L$ has squared length less than $2^{62}$ using Python integers. Cauchy–Schwarz bounds each partial dot product by the same number. The scaled test entries have magnitude below $2^{62}$, and the residual entries are checked below $2^{51}$ before row sums. Small sign tests use fraction-free elimination on Python integers with exact divisions.

For the central calculation at $s=p/q$, put $Q=qT-2pG$, $z=10^{11}$, $F=qzC$. Choose a rounded integer matrix $Y$ approximating $Q^{-1}F$ and compute $R=F-QY$ exactly. Then

$$
 F^TQ^{-1}F = F^T Y + Y^T R + R^T Q^{-1} R,\qquad
 0\preceq R^TQ^{-1}R\preceq R^TR/q .
$$

Use this enclosure and its $J$ conjugate in $qz^2 S(s)$. At the lower endpoint the conservative matrix passes all nine positive leading-minor tests. At the upper endpoint the optimistic matrix has eight positive pivots and a negative last pivot. The code checks the size of $Q$ before forming it in 64 bits and uses arbitrary-precision integers for the trial products and elimination.
