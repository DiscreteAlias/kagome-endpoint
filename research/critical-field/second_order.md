# A quadratic finite-size estimate at fixed excess

This is an analytic argument outside Lean. It uses the periodic defect estimates and the [mark inequality](square_root.md). Smooth localization in two different bases improves the order of the [formalized rate](../../PROOFS.md#two-sided-convergence).

Fix an integer $r>0$ and $\Delta>-1/2$, with transverse exchange one. Use the saturation cost at field $1+2\Delta$. Let $A_b(r,\Delta)$ be the minimum in a coarse $b$ by $b$ box defined as in [the pressure proof](pressure.md), with crossing bridges frozen empty. Let $e_r=\varepsilon(r,\Delta)$ and use the [periodic convention](../../physics/Kagome/Endpoint/Physical.lean) for $E_L(r,\Delta)$, namely `E n r Δ` at $L=3(n+3)$. We obtain, as $b$ and the compatible square side $L$ tend to infinity,
$$
 0\le A_b(r,\Delta)-e_r=O_{r,\Delta}(b^{-2}),\qquad
 |E_L(r,\Delta)-e_r|=O_{r,\Delta}(L^{-2}). \tag{1}
$$
The first estimate gives a lower enclosure from a finite-dimensional problem even when the infimum is a breakup threshold. The constants below are extremely large. No numerical conclusion about binding at the currently accessible sizes follows from them.

## Units and basis

Set $v=(1+2\Delta)/3$, $h=\max(1,v)$, $\rho=\min(1,v)/h$ and use $T=H_\Delta/h$ throughout the proof. In a [triangle](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Variational/Local.lean), $2H_\Delta$ has diagonal $j+\Delta j(j-1)$ at count $j$, with unit exchanges. Relative to the Heisenberg triangle, nonzero eigenvalues at count one have ratio 1, at count two the ratios are $v,(2+\Delta)/3$, and at count three the ratio is $v$. Kernels agree. Hence
$$
 \rho H_1\preceq T\preceq H_1
$$
term by term. All energies in the following estimates are divided by $h$.

For any reference color $c$ use orthonormal ring modes and bridge occupations. Let $M_c$ count marks and $D_c$ count centers whose ring has occupation different from one or an occupied incident bridge. The $D_c$ for different colors are diagonal in the **same physical occupation basis**. Also $D_c$ is diagonal in its own ring basis and commutes with $M_c$. We never require $M_c$ and $M_{c'}$ for distinct colors to commute. The local argument of [the mark estimate](square_root.md#restoring-the-ring-excitations) gives, on both plane and torus,
$$
 M_c\preceq 4H_1+3D_c,\qquad
 \sqrt{M_c}\preceq 4H_1+3\sqrt7\sqrt{D_c},\qquad
 T\preceq 27 M_c. \tag{2}
$$

## Choosing a reference crystal on the torus

Let $d$ be the number of defective fine vertices on a measured configuration. For sufficiently large compatible sides the periodic input to [the mark estimate](square_root.md#from-periodic-defects-to-a-diagonal-bound) gives $\langle d\rangle\le B\langle H_1\rangle$, where $B=2^{96}\texttt{Cover.gamma}$. We use only nonnegative excess. Pointwise,
$$
 \min_c D_c\le d^2. \tag{3}
$$
If $d\ge L$ this is automatic. Otherwise there is at least one clean row and one clean column. Every such line has a constant winning color, and their intersections force a common color $c$. The local pass test at a center on one of these lines gives exactly one ring particle and no incident occupied bridge for that color. Thus the centers counted by $D_c$ are confined to intersections of dirty rows and dirty columns.

### Controlling configurations compatible with two colors

Let $n=L^2/3$ be the number of rings of a color. For $c'\ne c$ let $Y$ count occupied spins on the $c$ rings whose fine edges do not touch color $c'$. They are bridges for $c'$, hence $Y\le3D_{c'}$ pointwise. On a single $c$ ring the corresponding count $Y_i$ has mean $1/2$ in the alternating reference since three of the six edges avoid $c'$. Write $P_i$ for its reference projection, $Q_i=I-P_i$ and $Z_i=Y_i-I/2$. We have $P_iZ_iP_i=0$, $\|Z_i\|\le3$ and $\sum_i Q_i\preceq M_c$.

For every unit vector,
$$
 \|(Y-n/2)\psi\|^2\le36n(1+\langle M_c\rangle).
$$
Indeed split $Z_i=Z_iQ_i+Q_i Z_i P_i$. The squared norm of the first sum on $\psi$ is at most $9n\sum_i\|Q_i\psi\|^2$. For the second sum the diagonal terms total at most $9n$. For $i\ne j$ its cross term is bounded by $9\|Q_j\psi\|\|Q_i\psi\|$, inserting the two commuting projections on the opposite factors. Apply Cauchy and the squared triangle inequality.

Set $\delta=2^{-32}$. If $D_{c'}\le\delta L^2$ then $Y\le n/4$. The preceding inequality and a union bound over the two other colors give
$$
 \Pr(\exists c'\ne c:\ D_{c'}\le\delta L^2)
 \le K (1+\langle M_c\rangle)/L^2,\qquad K=4096. \tag{4}
$$

On the coordinate subspace $D_c\le\delta L^2$, (3) gives $\sqrt{D_c}\le d$ except possibly on this event. Using the crude bound $L$ there, then (2) and $D_c\le\sqrt\delta L\sqrt{D_c}$ on this subspace, gives
$$
 \langle\sqrt{D_c}\rangle
 \le (B+4K/L)\langle H_1\rangle+K/L+3K\sqrt\delta\langle\sqrt{D_c}\rangle .
$$
The last coefficient is below $1/2$. Thus, for all sufficiently large $L$, the compression to this subspace in the fixed $r$ sector satisfies
$$
 T\succeq \alpha\sqrt{M_c}-I,\qquad
 \alpha=\rho/(4+6\sqrt7(B+4K)). \tag{5}
$$
Here the term $6\sqrt7 K/L$ in the estimate on $\sqrt{M_c}$ is harmless. We use (5) only for control of moments. It is never subtracted from the target energy. The same bound holds in the plane by the stronger plane mark inequality.

### Localizing the energy in the occupation basis

Put $f_c=1$ up to $D_c=\delta L^2/2$, decreasing linearly to zero at $\delta L^2$ and zero beyond. Add $f_* = 1-\max_c f_c$. Normalize this four-vector pointwise to Euclidean norm one, writing the result as $\chi$. The original norm is at least $1/\sqrt2$. A physical exchange changes each $D_c$ by at most four since each spin can affect at most two indicators for that color. Thus $\|\chi(w)-\chi(w')\|\le 64/(\delta L^2)$ across any nonzero off-diagonal entry.

For any real unit-vector partition $\chi$ diagonal in a basis, summing the energies of $\chi_i\psi$ multiplies each matrix element by $\langle\chi(w),\chi(w')\rangle$. Its difference from one is half the squared distance. Here the absolute off-diagonal row sums are at most $2L^2$ by the triangle rule. The energy error is therefore bounded by $4096/(\delta^2L^2)$ times the mass. On the support of $\chi_*$, (3) gives $d\ge\sqrt{\delta/2}\,L$, so this component costs at least $\rho\sqrt{\delta/2}\,L/B$ per mass. Each of the other three components belongs to a compression satisfying (5). Each such compression admits a trial of energy at most $27r$ by using $r$ two-particle rings. Thus the periodic bottom is at least the least of those three compressed bottoms minus $4096/(\delta^2L^2)$ for all sufficiently large $L$. The reverse inequality without the error follows by restriction.

## Uniform moment bound

Fix a color and abbreviate $M=M_c$. In the plane take lowest eigenvectors of finite principal matrices with eigenvalues approaching $e_r/h$. On the torus take a lowest eigenvector of a compression from (5). These are coordinate compressions in the ring basis, so (2), (5) and the grade bandwidth survive. Use unit vectors $\psi$ and eigenvalue $\lambda\le27r+1$. Every word has grade at least one.

Put $Y_3=\langle M^3\rangle$. The eigenvector identity with multiplier $f_l=l^{5/4}$, as in [the cutoff argument](square_root.md#a-cutoff-error-estimate), gives
$$
 \alpha Y_3 \le (\lambda+1)\langle M^{5/2}\rangle
 + \sum_{l\ge1}(f_{l+1}-f_l)^2\,27(l+1)\|\psi_l\|\|\psi_{l+1}\|.
$$
Here $\psi_l$ is the grade-$l$ part, and the off-diagonal block estimate follows from positivity and $T\preceq27M$. Since $(f_{l+1}-f_l)^2\le (25/16)\sqrt{l+1}$, the sum is at most $128\langle M^{3/2}\rangle$ by $2ab\le a^2+b^2$ and $l+1\le2l$. Hölder and $Y_3\ge1$ yield
$$
 Y_3\le F:=((27r+130)/\alpha)^6 . \tag{6}
$$
In particular the bound does not depend on the size of a principal matrix. Let $\eta$ be $\psi$ cut to grades $M\le t$. If $t^3\ge 2F$ its mass is at least $1/2$. The one crossing between grades $t,t+1$ gives
$$
 \langle\eta,(T-\lambda)\eta\rangle
 \le 27(t+1)\Pr(M\ge t)\le54F/t^2 .
$$
This follows from testing the eigenvalue equation against $\eta$. Its third moment before renormalizing is at most $F$.

## Opening seams in the ring basis

Now partition a second time, in the **ring basis**. In the plane use a periodic grid of coarse coordinate lines of spacing $s$. On the torus take $s=L$ and use fine coordinates for the centers, with one vertical and one horizontal line. In either case average over the $s^2$ independent pairs of integer offsets modulo $s$. A nearest-neighbor step of centers changes either coordinate by at most two. Choose $t=\lfloor s/64\rfloor$, with $s$ sufficiently large for (6) to give the preceding truncation.

For a support $S$ of $m\le t$ marks, take $g_S$ to be the vector on offsets whose value is the minimum distance of any mark to either family of lines, minus two, clipped below at zero. Distances are coordinate distances modulo $s$. Normalize $g_S$ in the uniform probability measure on offsets. In fact
$$
 \Pr\{g_S<s/(16m)\}\le 2m(5+2s/(16m))/s <1/2,
 \qquad \|g_S\|_2\ge s/(32m).
$$
The first estimate is a union bound over marks and axes. Across a transition the support is unchanged or gains or loses a nearest neighbor of a retained actor. Thus $g_S$ changes by at most two pointwise. Normalized vectors on adjacent words differ in norm by at most $128m/s$ using the denominator of the starting word.

Use the normalized functions as multipliers, with the uniform average replacing a sum of squared multipliers. Each row of grade $m$ has absolute sum at most $306m$ by the [triangle count](../matched-cutoffs/separation.md#model-and-operators), valid also before any Fourier transform. Indeed each of at most $6m$ terms has norm at most $9/2$ and at most 128 possible outputs. The partition identity and $2|a b|\le |a|^2+|b|^2$ bound the energy change on $\eta$ by
$$
 306\cdot8192\ \langle\eta,M^3\eta\rangle/s^2 .
$$
The total mass is preserved on averaging. Hence some offset gives a nonzero trial of energy per mass at most $\lambda+D(s)$ with
$$
 D(s)=108 F/\lfloor s/64\rfloor^2+2\cdot306\cdot8192 F/s^2. \tag{7}
$$

### From a torus to the plane

The chosen offset leaves all marked centers more than two steps in each coordinate from the respective seams. Lift their fine coordinates to the cut square. Every changed ring and both ends of each occupied bridge lift consistently. No marked centers can be adjacent through a seam. Extend by the same crystal color on the plane. This is an isometry on the retained words and preserves their cost matrix. Only marked actors contribute, with identical local ring and bridge data and all untouched factors in the reference state. Different reference colors are related by a fine translation. Thus
$$
 E_L(r,\Delta)/h\ge e_r/h-D(L)-4096/(\delta^2 L^2)
$$
for sufficiently large compatible $L$.

### From the plane to a finite box

For a finite plane trial the offset leaves all crossing bridges empty. Its energy is the sum of energies of the separate $s$ by $s$ boxes with empty crossing bridges, because each triangle uses one ring and a single facing bridge. Only finitely many boxes differ from the reference. Decompose in their individual charge sectors, which commute with the Hamiltonian compressed to empty crossing bridges. Select a sector with no higher quotient. Every word in this component still has at most $t$ marks since charge is diagonal in the ring basis.

Keep positive-charge boxes until their total first reaches or exceeds $r$. This takes at most $r$ boxes. Their total charge $r'$ satisfies $r'-r\le t$ since negative charge in any box is at most its number of marks in magnitude. Discard the other boxes, taking a partial trace if necessary. Their costs are nonnegative. Embed the kept boxes in a square array with $\lceil\sqrt r\rceil$ boxes per side and add one extra row and column of centers. Remove the particles of $r'-r$ reference rings in the extra row. This fits since $t\le s$ and costs zero, with all intervening bridges empty. The resulting density matrix has charge $r$, so it bounds the box minimum from above. Letting the principal eigenvalues approach the plane infimum gives
$$
  A_{\lceil\sqrt r\rceil s+1}(r,\Delta)/h-D(s)
  \ \le\ e_r/h\ \le\ A_{\lceil\sqrt r\rceil s+1}(r,\Delta)/h. \tag{8}
$$
The right inequality is extension by the crystal. Increasing the box size cannot raise the minimum by the same extension. For any large $b$ choose $s=\lfloor(b-1)/\lceil\sqrt r\rceil\rfloor$ to obtain the first estimate of (1).

Finally a box of side $b=\lfloor L/3\rfloor$ embeds in the compatible torus. Its two fine-coordinate spans are at most $2(b-1)$ and $3(b-1)$, and a neighbor adds at most two. There is no wraparound neighbor identification. Extend by the crystal as in the [compact trial](window.md#separation-from-seven-ninths). Then $E_L(r,\Delta)\le A_b(r,\Delta)$, giving the remaining direction of (1).

All constants concern fixed $r$ and $\Delta$. The argument neither exchanges a limit in $r$ with the size limit nor proves a claim at $\Delta=-1/2$. In particular the new estimate does not by itself turn a low-mark numerical gain into a strict comparison in the unrestricted problem.

## A finite test for a strict gap

At $\Delta=1$ define $D_1(s)$ by (5)–(7) with $r=1$, $h=\rho=1$. For the plane argument take $s$ with $\lfloor s/64\rfloor^3\ge2F$. Equation (8) and the [pressure formula](pressure.md) imply
$$
 W<e_1
 \quad\Longleftrightarrow\quad
 \exists\, p\ge2,\ b,s:\quad
 \frac{A_b(p,1)}p<A_{s+1}(1,1)-D_1(s).
$$
Any such strict inequality provides a positive lower bound on the single-excess gap at the edge by subtracting the left side from the right. Conversely, if the gap is positive, some fixed $p\ge2$ has $e_p/p<e_1$. First take $b$ large enough for the strict inequality against $e_1$, then $s$ large enough for the displayed test. This argument also works with $p=2$ fixed if the target is $e_2<2e_1$.

For an exact certificate it suffices to give a trial in the $p$ sector, a lower bound for the entire one-excess box matrix, and a rigorous error allowance. The matrices are finite with rational entries in physical occupation coordinates at this point. A search can enumerate the boxes and refine rational spectral enclosures. Its termination is guaranteed only in the strict case. The size condition inherited from (5)–(7) is enormous. Reducing the one-excess error at feasible sizes remains a separate problem.
