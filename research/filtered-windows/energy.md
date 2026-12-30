# A local energy fraction with no disk coefficient

At unit exchange write $H=\sum_f K_f$ for the sum of positive [triangle terms](../matched-cutoffs/separation.md#model-and-operators). On a compatible torus take any unit eigenvector with
$$
 0<\lambda\le\mu=0.1261 .
$$
This includes the charge-one minima on all sufficiently large compatible tori by [fixed-excess convergence](../critical-field/second_order.md), the [upper bound](../pair-response/README.md) and [positivity](../short-paths/README.md).

Consider all translates of a square of **fine** lattice anchors and sum the triangle costs in each square. Use open patches with their rim spins free. The following fractions refer to the energy in the positive local spectrum, averaged over windows as in (3).

| Anchor side | Window weights | Local spectral interval | Retained share of energy |
|---:|---|---|---:|
| 64 | One | $(0,0.2]$ | $>23.4\%$ |
| 63 | Product of sines, peak one | $(0,0.1261]$ | $>37.2\%$ |

The local operators differ between the rows. Both statements allow arbitrary mark counts. Neither is a bound on the norm retained by the [moving grid](../line-cuts/README.md#the-moving-grid). A positive energy mode may carry zero or negative excess. In particular these estimates alone do not give a competitive one-excess lower bound.

## A five-spin comparison

Two neighboring faces have costs $P,Q$ sharing one spin. Then
$$
 PQ+QP\succeq -c(P+Q),\qquad c=867/1000.                        \tag{1}
$$
The [rational check](energy.py) proves this in the six number sectors on five spins. With $A=2P,B=2Q$ the checked matrix is $1000(AB+BA)+1734(A+B)$. In a fixed count sector the diagonal of $A$ is the square of the count on the first face. The only other entries are ones for an exchange of unlike spins on that face. Use the second face for $B$. The check takes exact Schur complements at positive pivots and requires zero rows at zero pivots. The replacement $c=866/1000$ fails in the two-particle block. Disjoint faces commute and have positive semidefinite product.

## A moment estimate retaining distant pairs

Let $u$ be a nonzero nonnegative real profile on $b$ consecutive integers, zero elsewhere. Use a torus of side greater than $2b+2$. At anchor $y=(i,j)$ take the two triangular halves of the unit rhombus, with common side joining $y+e_1$ to $y+e_2$ for the two coordinate vectors $e_1,e_2$. Give both faces the weight $w_z(f)=u_{i-z_1}u_{j-z_2}$, interpreted periodically. Put
$$
 L_z=\sum_f w_z(f) K_f,\quad M_1=(\sum_i u_i)^2,\quad M_2=(\sum_i u_i^2)^2,\qquad
 \xi=\frac{\sum_i u_i u_{i+1}}{\sum_i u_i^2},\qquad \epsilon=2c(1-\xi).
$$
Then $\sum_z L_z=M_1 H$. With $C_{fg}=\sum_z w_z(f)w_z(g)/M_2$,
$$
 \boxed{\quad
 \frac{1}{M_2}\sum_z L_z^2+
 \sum_{\substack{f<g\\ f,g\ \mathrm{spin\ disjoint}}}
 2(1-C_{fg})K_f K_g\ \preceq\ H^2+\epsilon H .\quad}             \tag{2}
$$
Indeed $0\le C_{fg}\le1$ by nonnegativity and Cauchy–Schwarz. In the expansion, squares have coefficient one. Disjoint pairs match on both sides. Among the three neighbors of a triangle, one has the same anchor and correlation one. The other two differ by one coordinate step and have correlation $\xi$. Each of these unordered pairs costs at most $c(1-\xi)(K_f+K_g)$ by (1), giving (2). The entire second summand on the left is positive semidefinite and can also be dropped.

For a unit state of positive mean energy define the probability measure
$$
 \nu(I)=\frac{\sum_z\langle L_z\,{\bf1}_I(L_z)\rangle}{M_1\langle H\rangle}. \tag{3}
$$
This gives zero weight to every exact patch zero mode. By (2), for $t>0$,
$$
 \nu((0,t])\ \ge\
 1-\frac{M_2}{tM_1}\left(\frac{\langle H^2\rangle}{\langle H\rangle}+\epsilon\right). \tag{4}
$$
Indeed the omitted energy above $t$ is bounded by the second moment divided by $t$. The ratio inside the parentheses equals $\lambda$ for an eigenstate. For a superposition supported in $[0,\mu]$ it is at most $\mu$. A small mean alone would not justify this substitution.

For the flat profile of length 64, $M_2=M_1$ and $\xi=63/64$. At $t=1/5$ the lower bound is at least $7489/32000$. For $u_i=\sin(\pi i/64)$, $1\le i\le63$, the adjacency recurrence and finite trigonometric sums give
$$
 \xi=\cos(\pi/64),\qquad M_2/M_1=(32\tan(\pi/128))^2 .
$$
Use $x=(22/7)/64$. Then $\epsilon\le c x^2$ and $M_2/M_1\le(16x/(1-x^2/8))^2$. At $t=\mu$ these rational bounds give the second row.

## How to test the missing charge condition

Use the translation sum $\omega(O)=\sum_z\langle\tau_z(O)\rangle$ over all fine translations of a local operator. Put $h_0$ equal to the two face costs at the origin added together, and let $n_0$ count particles on the up triangle there. Every physical spin belongs to one up triangle. Thus a charge-one eigenstate of energy at most $\mu$ must give a positive local functional satisfying
$$
 \omega(n_0-I/3)=1,\qquad \omega(h_0)=\lambda\le\mu,\qquad
 \omega(L_0^2)\le M_2(\mu+\epsilon)\omega(h_0).                  \tag{5}
$$
It also obeys the [local stationarity and matrix inequalities](README.md#simultaneous-form-without-a-box-energy) at threshold $\mu$ on each neighborhood where the required terms fit. For a finite test, the common trace $\omega(I)$ is a free variable equal to the number of anchors on an actual torus. Require identical values for translates contained in the patch and consistency of all partial traces. Infeasibility of these relaxed constraints rules out low charge-one eigenstates on all large tori. Feasibility alone does not produce a state.

One can also resolve (4) by the particle count on the union of the window spins, since $L_0$ preserves that count. For example let $P$ select a specified set of such counts, $T=L_0{\bf1}_{(0,t]}(L_0)$ and $p=1-M_2(\mu+\epsilon)/(tM_1)$. An upper bound $\omega((I-P)T)\le\delta M_1\omega(h_0)$ would force
$$
 \omega(PT)\ge (p-\delta) M_1\omega(h_0).
$$
There is a stronger sufficient test using only polynomials. Put $V=L_0-L_0^2/t$ and denote the second sum in (2) by $J$. For **any** projection $P$ on the window spins, $PTP\succeq PVP$. Equations (2) and (3) give
$$
 \omega(PTP)\ge p M_1\lambda+(M_2/t)\langle J\rangle-\omega(V-PVP).
$$
The distant term can be dropped. For a count test the subtracted polynomial is $(I-P)V$, which gives credit for rejected energies above $t$. For a noncommuting collar test it includes both cross terms with $I-P$. In that case the left side measures energy in the low local spectrum **after** projecting the input. The unproved step is an upper bound small enough on the signed rejection for a useful charge test. Free rim spins and a frozen exterior still require a [boundary comparison](README.md#local-comparison).

Maximizing the percentage alone can be misleading. For an odd side $b$, give the central anchor weight one and all other anchors weight $1/b$. The same expansion works for this symmetric two-dimensional profile with $M_1,M_2$ the sum of weights and squared weights, and $\xi$ the adjacent autocorrelation divided by $M_2$ in either direction. Then $M_1$ grows linearly and $M_2<2$. Formula (4) tends to one for each fixed positive $t$ because most terms were rescaled. That limit does not resolve charge retention.

Run `python3 -B research/filtered-windows/energy.py` from the repository root. This research proof is outside Lean.
