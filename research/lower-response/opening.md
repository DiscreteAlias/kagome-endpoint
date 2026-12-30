# How much of a low-energy excitation must extend beyond two marks?

Use the [one-excess ring and bridge basis](../expanded-packet/README.md) at exchange one. Let $P_j$ select exactly $j$ marked centers, $P=P_1+P_2$, $A=P_1 H P_1$, $K_2=P H P$ on its range and $C_{ij}=P_j H P_i$. Energies here use $H$ in physical units. For a normalized state let $p_j=\langle P_j\rangle$ and $r=p_1+p_2$.

**There is no mark cutoff on the input state** in the following energy estimate. For every $0<s<2$,
$$
 \boxed{\displaystyle \langle H\rangle\ \ge\
 (2s-s^2)\,0.1995\,r-\frac{s}{0.45(2-s)}p_3.} \tag{1}
$$
At $s=0.72$, every state with cost at most $0.1261$ must have more than **4.02%** of its mass above two marks, using $p_3\le1-r$. This also holds for mixed states.

For any sequence of normalized plane trials approaching the infimum $e_1$, every limit of the first three probabilities satisfies
$$
 p_2\ge 0.425 p_1,\qquad p_3\ge 0.13212 (p_1+p_2).
 \tag{2}
$$
In particular $\liminf(1-r)\ge 0.13212/1.13212>0.1167$. These restrictions also hold in any momentum fiber whose infimum is at most $0.1261$. For the plane use the [upper bound](../pair-response/README.md). The inequalities leave open a much larger tail. A competitive numerical lower bound on $e_1$ alone is still missing.

## The first two rows of the Hamiltonian

The [integer checks](opening.py) below prove
$$
 K_2 \succeq 0.1995 I+0.45 C_{23}^*C_{23}, \qquad
 A \succ 0.1261 I,\qquad
 (A-0.1261 I)^2 \succeq 0.425 C_{12}^*C_{12}. \tag{3}
$$
In the first inequality extend $C_{23}$ by zero on singletons. The grade blocks through grade three are bounded and $H$ changes grade by at most one.

For a finite trial $\psi$, write $x=P\psi$ and $u=\|C_{23}x\|$. Apply positivity to $\psi-sx$ and use (3). This gives
$$
 \langle H\rangle \ge (2s-s^2)(0.1995r+0.45u^2)-2su\sqrt{p_3}.
$$
Minimizing over $u$ proves (1). Finite tests suffice, with extension by form closure.

For a minimizing sequence with limiting energy $e$, testing the eigenvalue equation in the first two rows gives an error tending to zero in norm. Indeed the form of $H-e$ is positive and tends to zero on the sequence. Its quadratic form is uniformly bounded on unit tests in $P$ so form Cauchy–Schwarz gives the assertion. Consequently
$$
 (0.1995-e)r+0.45u^2\ \le\ u\sqrt{p_3}+o(1)
 \ \le\ 0.45u^2+p_3/1.8+o(1).
$$
This yields the second bound of (2). For the first, $A-e$ is positive invertible, and by (3)
$\|(A-e)^{-1} C_{12}^*\|^2\le 1/0.425$.
Apply this to the singleton equation. The argument does not require existence of an eigenvector.

## Counting returns from a third mark

A transition from two to three marks adds an occupied bridge from an actor to a previously unmarked center. It leaves that new ring in the alternating reference. In any output word the new center is therefore a reference ring with just one occupied incident bridge. In reverse the hopping along that bridge must put the particle on its opposite ring.

There are two distinct ways to have two possible parents.

* With **one occupied bridge** in the output, its two endpoints can both be in the reference. Either end might have been added. For a parent with no occupied bridge, count the extra copy if the **emitting** ring ends in the reference. The other marked ring is untouched.
* With **two occupied bridges**, the output has a path of length two. Either leaf could have been added. For a parent with an occupied bridge, count the extra copy if the **non-emitting** ring was in the reference. The actor has degree two after the hop.

There are no more possibilities. For a fixed parent support different new edges give orthogonal outputs. Combine all amplitudes producing the same output from the same parent before squaring. Apply $|a+b|^2\le2(|a|^2+|b|^2)$ only at an output with two candidate parents. This bounds $C_{23}^* C_{23}$ by a direct sum $G$ over pairs of centers. The argument holds for arbitrary translations and phases.

## How the checks work

Use the ring matrices of [rings.py](../matched-cutoffs/rings.py). Each changed ring is expressed in its unnormalized basis columns $W$. A reference ring has coordinates $v=(1,-1,1,-1,1,-1)^T$ in the one-particle masks. A new edge in direction $j$ applies $J/2$ with $J=\mathrm{lower}(z,j) W$ to the emitting ring with $z$ particles. The new ring contributes its normalized reference. Exclude directions toward an existing center. For the ordinary squared norm use $J^T J/4$ and the Gram matrix on the spectator. In the first double-parent case add $J^T vv^T J/24$ when $z=2$. In the second case double the reference entry of the spectator Gram matrix. Sum over both actors and allowed directions. Thus `gram` returns $24G$ in the raw pair coordinates.

Use the [endpoint price calculation](../matched-cutoffs/four/two_price.md#verification-of-the-small-inequalities) on each adjacent pair, replacing its doubled matrix $B$ by
$$
 B-2(0.1995)\operatorname{diag}(d)-0.9G.
$$
This uses the same 256 pair coordinates, two sets of fifteen endpoint coordinates and rotations. A numerical solve proposes endpoint matrices. The order-286 paired inequality and the rotated sum at a singleton are checked by integer elimination. For nonadjacent pairs there are no singleton couplings. Check the corresponding difference directly, allowing all six opening directions on each ring. All shifts and extra Gram terms through the construction of the integer tests fit signed 64-bit arithmetic. The prices have magnitude below $10^{10}$ in units of $10^{-8}$, and the integer rotation matrices have one entry of magnitude twelve per row and column. The elimination uses Python integers.

For the singleton opening let $X,Y$ be the two endpoint matrices in doubled units on one bond and $D$ its diagonal Gram matrix. The squared physical opening on the bond has raw matrix
$$
 \frac1{24}[X\ Y]^T D^{-1}[X\ Y].
$$
The factor includes $1/4$ for energy and $1/6$ for the added reference ring. Set $R=X^T D^{-1}Y$. Integer multiplication verifies $R R^T R=64R$. Thus every nonzero singular value is eight. By Cauchy–Schwarz in singular coordinates the two cross terms are bounded by charging $RR^T/8$ and $R^TR/8$ to the two endpoints. Add these to the respective diagonal blocks and sum over all three oriented bonds, counting each endpoint role once at the tested singleton. The script forms the bound in units of $1/(24\cdot144)$ and verifies the last two inequalities of (3) by fraction-free elimination. This completes the estimates independently of momentum.
