# A spatial error bound from projected lines

The [sampled-strip refinement](windows.md) improves the sufficient size and the error coefficient below. It also gives a [direct radius for the relative-diameter estimate](exterior.md).

Let $e_1$ be the unrestricted plane one-excess infimum at unit exchange. Write $A_b$ for the [fixed-square minimum](../critical-field/pressure.md#finite-boxes-and-main-conclusions) with one excess and $b$ by $b$ coarse centers. Include all facing triangles with the crossing bridges held empty. Let $B=2^{96}\Gamma$ be the [defect coefficient](../critical-field/square_root.md#from-periodic-defects-to-a-diagonal-bound).

We can take either of the following coefficients $C$.

* $C=2B$ follows directly from that defect estimate.
* $C=2^{44}\Gamma$ follows from a [sharper count of exceptional lines](sharper.md). This step tracks the original counting inputs separately.

For every integer $s\ge120C$,
$$
 \boxed{\qquad A_{s-3}-5(C/s)^2\ \le\ e_1\ \le\ A_{s-3}.\qquad} \tag{1}
$$
This also works with any larger coefficient in place of $C$. Even at an arbitrary smaller side $s\ge4$, there is a [test using the actual projected lines](#a-test-using-the-actual-projected-lines).

For a given small error $\epsilon$, the sufficient side length now grows as $C/\sqrt\epsilon$, improving the cubic dependence on $B$ of the [moment estimate](../critical-field/second_order.md). The [relative exponential estimate](../strict-addition/localization.md) eventually beats a power law in relative diameter, but needs a quantitative separation from breakup. This comparison is independent of the strict increment and the breakup threshold. The [unrestricted energy floor](sharper.md#unrestricted-energy-per-excess) also improves at the same projection factor. The known $B$ is still extraordinarily large. The gain targets the dependence on that coefficient and isolates the behavior needed for a practical spatial estimate.

This is an analytic research proof outside Lean. The [constant check](check.py) uses only rational arithmetic.

## A soft count of occupied lines

Use the [fine coordinates](../../physics/Kagome/Endpoint/RingGeometry.lean) $x=(i-j,i+2j)$ for a coarse center $(i,j)$. Every nearest-center step changes **both** fine coordinates, each by one or two in absolute value. Set $c=\sqrt{44}$ and $\kappa=44^2=c^4$. For a set $S$ of marked centers, define
$$
 a_{tx}=\begin{cases}
 1 & x_1=t,\\
 c^{-|x_1-t|}/\kappa & x_1\ne t,
 \end{cases}
 \qquad
 m_1(S)=\sum_{t\in\mathbb Z}\min\{1,\sum_{x\in S}a_{tx}\}.
$$
Define $m_2$ with the second coordinate and put $m=m_1+m_2$. Each occupied line contributes one. Nearby empty lines receive a contribution that increases with the number of nearby marks. This will avoid a logarithmic loss in cutting large configurations.

We claim the following form bound for **all finite charge-one tests**, interpreting $m$ as a diagonal operator on orthonormal ring and bridge words.
$$
 m\ \preceq\ 2.01 C H . \tag{2}
$$

### Counting defects along lines

Write $D_x$ for the event that the ring count at $x$ differs from one or an incident bridge is occupied. This is diagonal in either the physical or the ring basis. Apply $m_1$ to the set of sites with $D_x=1$, denoting the result by $m_1(D)$. For a unit finite test, embed it as usual in arbitrarily large compatible tori with unchanged exterior. On measuring physical occupations, the [defect estimate](../critical-field/square_root.md#from-periodic-defects-to-a-diagonal-bound) gives $\mathbb E d\le B\langle H\rangle$ with $d$ the number of defective fine vertices.

We use two consequences of the same proof. At a site with $D_x=1$, either the site is defective or its winning color differs from the exterior color. Along a defect-free path, winning colors agree. The probability of any complete defect-free coordinate line having a nonexterior winner tends to zero, by the untouched-ring estimate there. These statements do not assert independence conditioned on the measured defects.

Consider first finitely many target lines $x_1=t$ and take the torus large enough to preserve their distinctness and the straight paths to them from the bounded region where $D_x$ can occur. Off the exceptional event, count one for each target line containing any defect. Their total is at most $d$. For a remaining target line and any $D_x=1$, the straight transverse path from $x$ to $(t,x_2)$ must encounter a defect $z$, possibly $x$ itself. Otherwise the target line has a nonexterior winner. The path has length $r\ge1$, and its weight in $m_1(D)$ is $c^{-r}/\kappa$. At a fixed defect and length at most $2r$ such ordered pairs of start and target are possible, since the target vertex is clean. Summing over $r$, taking the torus limit and increasing the target set gives
$$
 \langle m_1(D)\rangle
 \le\left(1+\frac{2c}{\kappa(c-1)^2}\right) B\langle H\rangle.
$$

### Restoring the full marks

Let $M_x$ be the mark projection at $x$ and $H_x$ the sum of that ring's six triangle costs. As in [the ring argument](../critical-field/square_root.md#restoring-the-ring-excitations),
$$
 M_x\preceq 2050 H_x+\frac{2049}{1024}D_x .
$$
Indeed only the one-particle star sector needs checking. For ring and bridge amplitudes $u,v$ and $(Cu)_j=u_j+u_{j+1}$, the ring mass off the alternating line is bounded by $\|Cu\|^2$. Here $2\langle H_x\rangle=\|Cu+v\|^2$ and $\langle D_x\rangle=\|v\|^2$.
Use $\|Cu\|^2\le1025\|Cu+v\|^2+(1+1/1024)\|v\|^2$, and the bridge mass contributes one further copy of $\|v\|^2$.

At fixed target $t$ abbreviate $a_x=a_{tx}$, $A=\sum_x a_xM_x$, $A_D=\sum_x a_xD_x$ and $L_x=\sum_{y\sim x}a_y M_y$. Use the local inequality with multiplier $a_x/\max(1,A-L_x)$. This commutes with $H_x$ since only a neighbor's mark can change. It also commutes with $D_x$. Summing on the left gives at least $\min(1,A)$.

The right side uses the diagonal estimate
$$
 \sum_x\frac{a_xD_x}{\max(1,A-L_x)}
 \le\left(1+\frac{12}{\kappa c}\right)\min(1,A_D).
$$
If $A_D<1$, use that all denominators are at least one. Otherwise changing the denominator to $\max(1,A)$ loses at most
$$
 \frac{\sum_x a_x M_x L_x}{\max(1,A)}\le \frac{12}{\kappa c}.
$$
Each neighboring pair has at least one endpoint off the target line, so $a_x a_y\le(a_x+a_y)/(\kappa c)$. Each endpoint has six neighbors and the pairs are ordered.

Finally $\sum_t a_{tx}=1+2/(\kappa(c-1))$. Dropping the denominator in the energy term and summing over both axes proves (2) with $C=2B$, since $B\ge 2^{96}$. The same computation with the sharper line bound gives the smaller value of $C$.

## The moving grid

For each offset $z\in\{0,\ldots,s-1\}^2$ let $d_z(x)$ be the smaller of the distances from the two fine coordinates $x_i$ to their grid lines $z_i+s\mathbb Z$. With $\lambda=\log44$ and width $w>0$ use
$$
 X_z(S)=\lambda^{-1}\log\sum_{x\in S}c^{-d_z(x)},
 \qquad g_z(S)=\max(0,\min(1,(-1/2-X_z(S))/w)).
$$
Every charge-one support is nonempty. Write $\mathbb E_z$ for the uniform average over offsets. Then
$$
 \mathbb E_z\,g_z(S)^2\ge1-\frac{(8w/3+13)m(S)}s. \tag{3}
$$
Indeed for $0<t\le1$ let $r=\lceil 1+2wt+4\rceil$. If $g_z<t$ then $\sum_x c^{-d_z(x)}> c^{-1-2wt}$. Select all lines in each axis at distance at most $r$ from a grid line of that axis, using each line only once. The sum of their contributions to $m$ is at least one. If any contains a mark this is immediate. Otherwise choose, for each mark, the closest grid line realizing $d_z(x)$ and move $r$ steps from that grid line toward the mark. The resulting line receives from that mark raw weight $c^{r-d_z(x)}/\kappa$. The total raw weight exceeds one since $c^4=\kappa$. Capping each line at one still leaves total at least one.

For any fixed line the probability of selection is at most $(2r+1)/s$. Thus $\Pr_z(g_z<t)\le(4wt+13)m(S)/s$. Integrate against $2t\,dt$ on $[0,1]$ to get (3).

## Cost of varying the cutoff

Let $\psi$ be a normalized lowest eigenvector on a finite principal submatrix in the word basis with energy $E$. We have
$$
 \langle g_z\psi,(H-E)g_z\psi\rangle\le1.481/w^2 . \tag{4}
$$
For a diagonal multiplier on supports the eigenvector equation gives the [localization identity](../strict-addition/localization.md#weighted-eigenvectors). Only pairs of supports differing by one mark contribute. Group each opening and its reverse before taking absolute values. The right side to be bounded is at most
$$
 \frac1{w^2}\sum_{S,x,h} |\langle\psi_{S'},T_{x,h}\psi_S\rangle|\,|X_z(S')-X_z(S)|^2 ,
$$
where $x\in S$, $h$ ranges over the six directions, $y=x+h\notin S$, $S'=S\cup\{y\}$, and $T_{x,h}$ is the physical opening. The sum uses only increasing support.

Use the [orthogonal leaf estimate](../strict-addition/grid.md#orthogonal-incoming-leaf-projections) with scalar coordinate $-d_z(x)/2$ replacing $u\cdot x$. Translation covariance is unnecessary on a plane test. In detail, put
$$
 p_S(x)=c^{-d_z(x)}\big/\sum_{i\in S}c^{-d_z(i)},\qquad
 b=c^{d_z(x)-d_z(y)},\qquad F(b)=\log^2(1+b)\sqrt{1+1/b}.
$$
Then $p_{S'}(y)=bp_S(x)/(1+bp_S(x))$ and $\lambda\Delta X_z=\log(1+bp_S(x))$. As $b\le44$, the cited monotonicity gives
$$
 |\Delta X_z|^2\le \frac{F(b)}{\lambda^2}\sqrt{p_S(x)p_{S'}(y)}.
$$
The opening has norm at most $1/\sqrt2$ and lands where the new mark $y$ has a reference ring and just one incoming bridge. At fixed $S',y$ the projections onto these six possibilities are orthogonal, and each direction fixes the predecessor. Thus Cauchy–Schwarz gives the bound
$$
 \frac{\sqrt{4F(44)^2+2F(c)^2}}{\lambda^2\sqrt2\,w^2}<\frac{1.481}{w^2}.
$$
Here the incoming sum of squares weighted by $p_{S'}(y)$ is at most one. On the outgoing side, four nearest steps change the distance by at most two, the other two by at most one. The latter are $\pm(1,1)$ in fine coordinates. Use the increase of $F$ and $\sum_{x\in S}p_S(x)=1$. This proves (4).

## What fits between the cuts

Where $g_z$ is positive each marked center has both fine coordinates at distance greater than one from the corresponding grid lines. Between successive grid lines the allowed coordinates are offset by $2,\ldots,s-2$. Thus every such rectangle has fine spans at most $s-4$, and no neighboring marked pair straddles rectangles. The inverse map $((2x_1+x_2)/3,(x_2-x_1)/3)$ puts each rectangle inside some coarse square of side $s-3$ centers.

A finite region of coarse centers with empty crossing bridges has a minimum cost **nondecreasing in particle number**. Write $H'=K+V$ on these spins with $K$ the one-body part and $V$ the diagonal density interactions, both nonnegative. In the $n$-particle sector with $n\ge1$, summing over the hard-core removals $b_j$ gives
$$
 \sum_j b_j^* H' b_j=(n-1)H'-V,\qquad
 \sum_j b_j^* b_j=nI .
$$
Indeed each one-body term is counted $n-1$ times and each density product $n-2$ times. This is the [grouped removal identity](../strict-addition/README.md#the-grouped-commutator) without a spatial weight. At least one removal from a minimizing vector costs no more in quotient.

All bridges between different rectangles are empty. Compression leaves a sum of independent regional energies, including the costs on the facing triangles. Each term preserves its regional particle number. Unused centers are in the reference. In any joint charge block at least one rectangle has positive excess since the total is one. By removal, this rectangle alone costs at least its one-excess minimum, which is at least $A_{s-3}$ by padding with reference rings inside the square. Other regions have nonnegative cost. These comparisons allow arbitrary entanglement. Only finitely many rectangles from a finite test need be retained. Consequently
$$
 (A_{s-3}-E)\|g_z\psi\|^2\le 1.481/w^2 .
$$

## A test using the actual projected lines

Average over offsets. Use a sequence of unit lowest vectors of finite principal matrices approaching $e_1$. If $M_*$ bounds the upper limit of their expectations of $m$, then for any $s\ge4$ and $w>0$ with positive denominator,
$$
 0\le A_{s-3}-e_1\le
 \frac{1.481}{w^2\big(1-(8w/3+13)M_*/s\big)}. \tag{5}
$$
The first inequality follows by extending the square by the crystal. For the upper bound apply (3), taking the limit after the average. A bound for a single trial need not suffice for $M_*$. Alternatively, a uniform positive lower estimate on the limiting mean retained mass $\mathbb E_z\|g_z\psi\|^2$ can replace the parenthesized factor in (5).

By (2) and the [packet upper bound](../dressed-packets/README.md), take $M_*=2.01 C\cdot0.1261$. Setting $w=s/C$ and using $s\ge120 C$ proves (1). This leaves room to improve the projection estimate using information specific to minimizers. A small mean soft count of occupied lines is sufficient, with no higher moments required.

Run `python3 -B research/line-cuts/check.py` from the repository root to check the numerical inequalities.
