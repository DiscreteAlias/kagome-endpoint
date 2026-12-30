# A neutral bound excitation below one excess

At the spin-$1/2$ Heisenberg point with unit exchange let $\Omega$ be the fixed exterior crystal. Let $e_0^\circ$ be the plane infimum on **nonempty** neutral words, equivalently the neutral subspace orthogonal to $\Omega$. Write $e_1$ for the unrestricted one-excess cost at saturation. Then
$$
 \boxed{\quad 0<e_0^\circ<e_1.\quad}                                 \tag{1}
$$
At every minimizing neutral momentum the bottom is an isolated eigenvalue of finite multiplicity in the nonempty neutral fiber. The global bottom of the neutral breakup channels is $\min(2e_0^\circ,e_1)$. In particular the neutral excitation lies strictly below the continuum of a separated excess and a vacancy.

The proof uses the [earlier one-excess upper bound](../../README.md#results) $e_1<51/400$, positivity and the weighted removal estimates. A separate [264,181-row trial](#a-large-diameter-trial) gives
$$
 e_0^\circ \le
 \frac{1645724393550166802}{30347357356841805747}<0.054229578352 .
$$
These comparisons concern saturation energies. The neutral excitation leaves the number of flipped spins unchanged. It cannot by itself establish $W<e_1$ or determine the lower critical field. This is research outside Lean.

## Removing a particle and subtracting the crystal

Take a normalized lowest vector $u$ on a finite principal matrix of [orthonormal words](../matched-cutoffs/separation.md#model-and-operators) in charge one. Write $\lambda$ for its energy and $p_i$ for its squared mass at exactly $i$ marks. A sequence of such minima tends to $e_1$. Take $0<\lambda\le0.128$. Use $H=K+V$ with $K=\frac12\sum_f Q_f^*Q_f$, $Q_f=\sum_{j\in f}b_j$ and $V$ the sum of all occupied pairs on triangles. Here $b_j$ removes a particle from site $j$.

Use the [grouped cell commutator](../strict-addition/README.md#the-grouped-commutator) and [logarithmic cutoff](../strict-addition/README.md#a-two-dimensional-cutoff-for-removal). At cell $z$, $f_z$ is one within distance one of a mark and vanishes at distance $L$ and beyond. Let $M$ count marks and $Y=\langle M\rangle_u$. With $I_z$ the cell's six ring sites and three assigned bridges, put $v_j=b_j f_z u$ for $j\in I_z$. Those estimates give
$$
 \sum_j\langle v_j,(H-\lambda)v_j\rangle
 \le -\lambda-\langle V\rangle_u+\frac{4896Y}{\log L},\qquad
 \sum_j\|v_j\|^2\le9(2L+1)^2Y.                                      \tag{2}
$$
The extra $-\langle V\rangle$ comes from the removal commutator $-H_2=-H-V$. Keeping it is important here.

Let $\widehat v_j=(I-|\Omega\rangle\langle\Omega|)v_j$. Since $H\Omega=0$, the left side of (2) increases by exactly $\lambda B$, where
$$
 B=\sum_j|\langle\Omega,b_j u\rangle|^2 .
$$
Indeed a nonzero projection requires the removed site to lie on a marked ring or an occupied bridge. In both cases the assigned cutoff was one. We claim
$$
 B-\langle V\rangle_u/\lambda\ \le\ 1.082p_1+0.48p_2\ \le\ 249/250.     \tag{3}
$$

### The two sources of a vacuum projection

A ring removal can reach $\Omega$ only from a single ring with two particles. A bridge removal can do so only with that bridge occupied and all rings in their reference modes. These give distinct terms in the sum over $j$. To estimate the interaction, enlarge the second input space to arbitrary one-particle states on the two endpoint rings, keeping every other ring in reference and all other bridges vacant. The singleton spaces and these enlarged bridge spaces are mutually orthogonal and reduce $V$. This follows from conservation of ring counts and bridge occupations by $V$, and vanishing of $V$ on untouched reference rings. On the remaining summand discard $V\succeq0$.

* On one doubly occupied ring separate the nine nonadjacent pairs from the six adjacent pairs. In the map to the six removal amplitudes, each column has two nonzero entries of absolute value $1/\sqrt6$. Each row has three in the first group and two in the second. The squared operator norms on the two groups are at most $1$ and $2/3$ by the product of absolute row and column sums. The second group costs one in $V$. Apply $\|a+b\|^2\le(1+t)\|a\|^2+(1+1/t)\|b\|^2$ at $t=0.082$. After subtracting $V/\lambda$ the two coefficients are at most $1.082$ and $(1+1/t)2/3-1/0.128<1.082$.
* With one occupied bridge the amplitude is projection of the two rings onto their alternating product. Split the physical configurations according to whether both particles avoid the two sites facing this bridge on their respective rings. The squared norms of the two restrictions of the reference product are $4/9$ and $5/9$. The second group costs at least one in $V$. At $t=0.08$ the two coefficients are at most $1.08(4/9)=0.48$ and $(1+1/t)5/9-1/0.128<0.48$.

This proves the first inequality in (3).

### The singleton equation pays the remainder

Let $x,y$ be the one- and two-mark parts of $u$. Let $A$ be the one-mark block and $C$ the opening from one to two marks, both compressed to the finite principal matrix. Then
$$
 A\succeq0.38 I,\qquad C^*C\preceq A,\qquad (A-\lambda)x=-C^*y .
$$
For the first claim, on each full ring use positive weights $382,1000,1236$ on the pair masks at circular separations $1,2,3$. The diagonal minus the weighted absolute off-diagonal sum divided by the row weight equals respectively
$$
 3-1000/382,\qquad 2-(382+1236)/1000,\qquad 2-2000/1236.
$$
All exceed 0.38. Congruence by the diagonal weights and diagonal dominance prove the bound, which passes to any principal submatrix.

For the second claim each bridge output has at most two possible parent centers. Bound its squared norm by twice the sum of the two separate squares after combining amplitudes at each parent. For an actor and direction the map is $J/2$ followed by occupying the bridge, with $J$ the sum of the two facing annihilators. The resulting bound $\sum J^*J/2$ is exactly the singleton kinetic form, dominated by $A$. Zero extension on the input and projection on the output preserve the inequality. The last equality holds because a triangle changes mark count by at most one.

Apply $A^{-1/2}$ to the equation on the singleton space. Since $\|A^{-1/2}C^*\|\le1$ and $(a-\lambda)^2/a$ increases for $a>\lambda$,
$$
 p_2\ge \frac{(0.38-0.128)^2}{0.38}\,p_1\ge p_1/6 .
$$
If the singleton space is absent the claim is immediate. This proves (3), since $p_1+p_2\le1$ and $(6\cdot1.082+0.48)/7=249/250$.

### Uniform strict gain

The [mark estimate](../critical-field/square_root.md) gives $H\succeq\beta\sqrt M$ at nonnegative charge. Thus $\lambda\ge\beta$ and $e_0^\circ\ge\beta>0$. The [principal minimum estimate](../strict-addition/README.md#setup-and-constants) gives $Y\le Y_*=(32/\beta)^2$. Fix one integer $L\ge\exp(2500000Y_*/\beta)$. The total shifted energy after projection is at most
$$
 -\lambda/250+4896Y/\log L\le-\beta/500.
$$
The projected norms have sum of squares at most $9(2L+1)^2Y_*$. Some nonzero projected vector therefore has quotient at most
$$
 \lambda-\frac{\beta}{4500(2L+1)^2Y_*}.
$$
It is a finite nonempty neutral disturbance. The gain is uniform along the minimizing sequence, proving (1). Its size is far too small for an accurate numerical gap.

## Neutral breakup and isolation

Use the [two-copy proof](../critical-field/breakup.md#operators-and-the-escape-threshold) on nonempty words at charge zero. Both sides of each split must be nonempty. In each momentum fiber the essential bottom equals the infimum of the common-translation two-copy energies for charges $q,-q$. For the upper direction shift one copy horizontally in each finite trial, obtaining arbitrarily many mutually uncoupled isometric copies. For the reverse direction use the sine and cosine of an angle rising linearly from 0 to $\pi/2$ between grades $t/2$ and $t$ for even $t$. The grade coupling bound $27(l+1)$ gives splitting error at most $27\pi^2/t$ per unit mass and the upper grades cost at least $\beta\sqrt{t/2}$. Exclude the finitely many orbits of grade at most $t$ and graph diameter at most $2R(t-1)$. The [ordered partition bound](../matched-cutoffs/separation.md#bottom-of-the-essential-spectrum) on the low part gives the channel floor minus $306t2^{t+1}/R^2$. No step uses a positive total charge. Pass to the form closure with the finite exclusions, then let $R$ and next $t$ tend to infinity.

For continuity use the pair of coordinate maxima of the support as the translation anchor, since division by the total charge is unavailable. Each coordinate changes by at most one on a transition. The absolute row bound $306t$ on the grade compression gives norm continuity after rephasing. A one-particle ring mode of angle $2\pi/3$ has quotient $1+\cos(2\pi/3)=1/2$ at every momentum. Thus the same grade splitting gives uniform convergence of the compressed bottoms to the full bottom, once the high floor exceeds $1/2$. A minimizing momentum exists.

After minimizing over total momentum the two-copy infimum is
$$
 \min(2e_0^\circ,e_1).
$$
Indeed the independent plane infima add. For $q\ne0$ the negative sector has infimum zero by isolated empty rings, and the positive costs are increasing by [strict addition](../strict-addition/README.md). A single distant empty ring can absorb arbitrary momentum at zero cost. Both entries in this minimum are strictly above $e_0^\circ$ by (1). This proves isolation and finite multiplicity at every minimizing momentum and a strict comparison in a neighborhood of each. The argument does not identify the minimizing momentum or the internal wave function.

## A large-diameter trial

Let $B_D$ be the one-excess plane infimum with **every word** of coarse sup diameter at least $D$. For every finite $D$,
$$
 e_1\le B_D\le e_1+e_0^\circ < 0.180321859157 .
$$
Place finite approximations to the two plane minima far enough apart that every pair of supports is separated by at least $D+2$. Neither factor can disappear. The product has charge one, the norm factors and the energies add. Take the infimum and use the [four-amplitude bound](../pair-response/README.md) and the neutral trial above. This also bounds the infimum of the one-excess essential spectrum over momenta from above. Another option, two excesses and a distant hole, gives the channel $e_2$ with a weaker trial bound $2(0.12609228080457)$. Both channel energies strictly exceed $e_1$. This construction leaves the quantitative competition at finite diameter unresolved.

## Replay

Run `bash research/neutral-mode/run.sh` on Linux with Bash, GNU C++17, GNU core utilities and Python 3.10 or newer. Use `quick` as the argument to check the saved quotient, ring rows and rational constants alone.

* [construct.cpp](construct.cpp) starts from excited one-particle ring modes. Seven rounds propose new words from the action of $24H$ on at most 36,000 leading inputs ranked by squared norm. They restrict the changed rings to five, marks to seven and encoded entries to eight. Integer iterations take half a diagonally scaled step with shift $1.2$ in the units of $24H$. This selects a test vector without requiring convergence of an eigensolver.
* The full replay checks the generated row digest. It then uses both [group and scatter contractions](../expanded-packet/README.md) with the input charge check changed from one to zero. Both must reproduce [the same table](result) byte for byte. The input has no empty word. The nonzero rows use one through six marks.
* At zero momentum [check.py](check.py) checks reversal symmetry and takes the sum of all signed `N` coefficients divided by twice the sum of the `D` entries. This calculation supplies an upper bound only. The analytic strict comparison (1) is independent of this packet.
