# A mark bound without a cutoff

These are analytic deductions from the periodic estimates, outside Lean. Energy means the Heisenberg saturation cost at $J=1$. On each triangle the **doubled** cost has diagonal $n^2$ at particle number $n$ and unit exchanges. Its eigenvalues lie in $[0,9]$. Use the orthogonal ring basis with the alternating one-particle reference and bridge occupations, extended by the color-zero crystal outside a finite set. Write $M$ for the number of marked centers, $H$ for the cost and $r$ for the excess relative to the crystal. The nonempty sector excludes the reference word. It is invariant because each triangle kills the reference.

Set $\Gamma=\texttt{Cover.gamma}$ from the [periodic estimates](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Cover/Counting.lean) and put

$$
 B=2^{96}\Gamma,\qquad A=6\cdot 2^{53}(1+2^{-99}),\qquad
 \beta=(4+3\sqrt7 B)^{-1}.
$$

For every integer $r$ we have the form bounds on finite word sums

$$
 \boxed{\ \beta\big(\sqrt M+3\sqrt7 A\,r I\big)\ \preceq H\ \preceq 27 M.\ }
$$

In particular the same positive lower bound $\beta\sqrt M$ works for **zero and every positive excess**. In the nonempty neutral sector the energy is at least $\beta$. For any number of independent nonempty regions with charges summing to a nonnegative integer, the signed terms add before being dropped. Thus $\sum_i H_i\succeq\beta\sum_i\sqrt{M_i}\succeq\beta\sqrt{\sum_i M_i}$, even with negatively charged components and entanglement. Restricting the total marks preserves the inequality. These constants are far too small for a useful numerical comparison at five marks.

## From periodic defects to a diagonal bound

For a unit finite test, extend by the reference to square tori of side $L$ divisible by three, with $L$ arbitrarily large. For sufficiently large $L$, the excess is $r$ and the energy expectation equals its plane value $E$. Local terms away from the changes kill the reference. Measure in the physical occupation basis and count the defective fine vertices $d$ from [Color.Events](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Color/Events.lean) at $\tau=2^{20}$.

The positive-excess hypothesis of `LocalSpin.physical_budgets` is unnecessary for the following signed version. Use the inputs to that lemma, in particular `Cover.estimates` with `Quantum.physical_Q` for the actual particle count $k=\mathrm{packing}+r$. Let $W$ denote `Spin.weight`. The inequalities `LocalSpin.weight_le_incidence` and `LocalSpin.incidence_le_cost` give
$W\le(3/2)\,\mathrm{incidence}\le 3E$ since `LocalSpin.gap 1` is $1/2$. The failure and ambiguity expectations $f,z$ satisfy

$$
 \mathbb E d\le f+z,\qquad
 f\le 2^{94}\Gamma W-6\cdot2^{53}r,\qquad
 z\le 2^{-99} f+2^{19}W .
$$

These follow respectively from `defect_count_le`, [`Guide.close`](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Closing.lean) and the ambiguity estimate $z\le(f+z)/2^{100}+2^{18}W$. Since $\Gamma\ge1$ we obtain

$$
 \mathbb E d + A r \le B E .
$$

Let $D_i$ indicate that the ring at center $i$ has particle count different from one or some incident bridge is occupied. Put $D=\sum_iD_i$. Both $D_i$ and $D$ are diagonal in the occupation and ring bases. Each $D_i=1$ forces the fine vertex $i$ to be defective or to have winning color different from zero. Indeed at a clean vertex the chosen color passes all tests on the $\tau$-ball. Winning color zero forces exactly one touching occupation at the center. It also forbids all incident bridges since each joins colors one and two. In the [ring geometry](https://github.com/DiscreteAlias/kagome-endpoint/blob/22868b35b2bc1783b1f87392591b76308d5dc964/physics/Kagome/Endpoint/RingGeometry.lean), writing $u,v$ for the fine axis steps, their up anchors relative to $i$ are
$0,v-u,-u,-u-v,-v,u-v$. These are within two steps.

A defect-free fine row or column has constant winning color by `Color.clean_edge`. On each such line there are at least $L/3-a$ untouched color-zero rings, where $a$ is fixed by the test. For a specified nonzero winning color, the unique occupied edge on each of those rings must touch that color, by the up-anchor test. The untouched ring occupations are independent, with probability $1/2$ to touch the specified color. This is an **unconditional** estimate on a necessary event. No independence conditional on the winner or on cleanliness is used. By a union bound the probability of any clean line with nonzero winner is at most $4L\,2^{-(L/3-a)}$.

Off this event every vertex counted by $D$ belongs to both a row and a column containing a defect. Hence $D\le d^2$. Always $\sqrt D\le L$. The distribution of $D$ is independent of $L$ once the test fits. Letting $L$ tend to infinity proves

$$
 \langle\sqrt D\rangle+A r\le B E .
$$

## Restoring the ring excitations

Let $M_i$ be the mark projector, $S_i$ the sum of the six triangle costs at ring $i$. Then
$0\preceq S_i\preceq27 M_i$ because $S_i$ kills the unmarked actor. Also

$$
 M_i\preceq 4S_i+3D_i.
$$

In every local particle sector except one, $D_i=I$. In the one-particle sector write $u$ and $v$ for the six ring and six bridge amplitudes. Let $(Cu)_j=u_j+u_{j+1}$ cyclically. Then $2\langle S_i\rangle=\|Cu+v\|^2$ and $\langle D_i\rangle=\|v\|^2$. Since the eigenvalues of $C^*C$ are $0,1,1,3,3,4$ with the alternating kernel, we have
$2\|Cu+v\|^2+2\|v\|^2\ge\|Cu\|^2\ge\|u_\perp\|^2$,
where $\perp$ removes the reference direction. This proves the local inequality.

Let $R_i$ count marks outside $i$ and its six neighboring centers. It commutes with $S_i$. Multiply the local inequality by $(1+R_i)^{-1/2}$ and sum. On $M_i=1$,
$1+R_i\le M\le7(1+R_i)$. Since $D_i\le M_i$ and $D\le M$ this yields

$$
 \sqrt M \preceq 4 H+3\sqrt7\,D/\sqrt M
 \preceq4H+3\sqrt7\sqrt D ,
$$

with the quotient zero on $M=0$. The signed bound follows. Every inequality transfers to each common-translation fiber on finite tests by summing translates with their phases in growing boxes and dividing by the volume. The boundary error tends to zero for each fixed test, as the action on a word has finite support. The inequalities extend to the closed energy form from this core by approximation.

## The power is sharp

For fixed $r\ge0$ choose $L$ a large multiple of three in the **plane**. Remove all alternating rings centered in the fine coordinate square $[0,L)^2$, leaving those sites in vacuum. Insert alternating color-one rings centered in $[1,L-1)^2$. These are disjoint from one another and from the retained exterior rings. This operation loses $b=O(L)$ particles with $b\ge0$, since the original square contains equal numbers of centers of each color. Replace $b+r$ widely separated, distant color-zero rings by unit two-particle states. The resulting finite test has excess $r$ and cost $O(L+r)$, since all triangles wholly inside either crystal have zero cost. If $r=0$, project away any reference component. This does not change the two unnormalized forms below, as both kill that word.

On occupation measurement each inserted ring independently contributes a color-one to color-two edge with probability $1/2$, i.e. an occupied bridge in the color-zero geometry. With probability tending to one, the count of these bridges exceeds $cL^2$ for some $c>0$. They force at least one mark per three bridges, since each bridge has two endpoints and there are at most six incident bridges per marked center. This last inequality is diagonal in the ring basis and the bridge count has the same distribution in both bases. Consequently $\langle M^\alpha\rangle\gtrsim L^{2\alpha}$ for $\alpha>0$. There is no uniform bound $H\succeq c_\alpha M^\alpha$ with $c_\alpha>0$ and $\alpha>1/2$ in this class.

## A cutoff error estimate

For any one of the nonnegative-total-charge problems above, use total marks for $M$. The domain may be a region, a separated channel, a direct sum of channels, or a translation fiber. Write $e$ for the bottom on finite tests and $e_t$ for its version with $M\le t$. Every local term preserves its actor and can change the mark status of at most one neighbor. Thus the matrix is block tridiagonal by grade. By positivity and $H\preceq27 M$, the block from grade $l$ to $l+1$ has norm at most $27\sqrt{l(l+1)}$.

Choose $\Lambda>e$. Put

$$
 n=\lfloor t/2\rfloor,\qquad
 w=\left\lceil\sqrt{\frac{108(t+1)}{\beta\sqrt n}}\right\rceil,\qquad
 j=\left\lfloor\frac{t-n}{w}\right\rfloor .
$$

For $n\ge1$, $\beta\sqrt n\ge2\Lambda$ and $j\ge1$,

$$
 0\le e_t-e\le R_t:=\frac{27(t+1)}{2^j-1}.
$$

In particular this is $O(\exp(-c\,t^{3/4}))$ for some $c>0$. No infinite-volume ground vector or spectral gap is assumed.

Take finite principal matrices with lowest eigenvalue $E'\le\Lambda$ tending to $e$, and a normalized minimizing eigenvector $\psi$ in each. All previous form bounds hold on the compressions. Write $\psi_l$ for its grade components, $p_a=\sum_{l\ge a}\|\psi_l\|^2$. For a real grade multiplier $f$, the eigenvalue equation gives the exact identity

$$
 \langle f\psi,(H-E')f\psi\rangle
 =-\sum_l(f_{l+1}-f_l)^2\operatorname{Re}\langle \psi_l,H\psi_{l+1}\rangle.
$$

For $n\le a\le t-w$, take $f$ zero through $a$, linear to one at $a+w$, then constant. The right side is at most $27(t+1)p_a/w^2$, using $2xy\le x^2+y^2$. The left side is at least $\beta\sqrt n\,p_{a+w}/2$. Thus $p_{a+w}\le p_a/2$, so $p_t\le2^{-j}$. Use the same identity with the indicator of grades through $t$. Its norm squared on $\psi$ is at least $1-p_t$ and the one crossing costs at most $27(t+1)p_t$. Taking the limit proves the claim.

With the notation of the matched-cutoff separation argument, choose a common $\Lambda$ above both limiting energies. The global matched difference satisfies

$$
 \big| (c_t-a_t^{(2)})-(2\varepsilon(1,1)-\varepsilon(2,1))\big|\le R_t
$$

because each of the two truncation errors belongs to $[0,R_t]$. Here $c_t$ refers to the **one-plus-one channel**. Identifying the lowest channel of the complete exterior is a separate question. This estimate establishes convergence but supplies no usable sign at the small cutoffs currently tested.
