# A quadratic momentum-grid error uniform in the charge

At unit exchange take any integer excess $r\ge1$ and let $E(k)$ be the bottom in its plane momentum fiber. This can be the unrestricted problem or the compression onto **any nonempty fixed collection of word orbits** with the form defined by closure on finite profiles. In the latter case the set of orbits must be independent of momentum. Define
$$
 \rho(v)=\max(|v_1|,|v_2|,|v_1-v_2|).
$$
These are the largest absolute phases on a nearest-center step before reduction modulo $2\pi$. Use the [ring and bridge coordinates](../matched-cutoffs/separation.md#model-and-operators).

At every minimizing momentum $k_*$, including a degenerate minimum, we have
$$
 0\le E(k_*+v)-E(k_*)\le 1.025\,\rho(v)^2. \tag{1}
$$
There is no assumed differentiability, isolated eigenvalue, limit on the number of marks, or spatial cutoff in (1). With $G_N$ the minimum energy on the square momentum grid of spacing $2\pi/N$, this gives
$$
 G_N-\frac{18}{N^2}\le \inf_k E(k)\le G_N.
$$

For example, let $G_{D,N}$ use [relative diameter at most $D$](localization.md) at one excess. Combining the bounds gives the **unrestricted** enclosure
$$
 \boxed{\qquad G_{D,N}-18/N^2-J b_D\le e_1\le G_{D,N}.\qquad}
$$
Here $J b_D$ is the explicit spatial error from the linked proof, or the smaller one derived below. Certified lower and upper bounds on the grid energies can be substituted on the corresponding sides. The grid contribution is below $10^{-6}$ at $N=4250$, independently of $D$. The spatial error and the matrix sizes still make high accuracy impractical. This is an analytic research result outside Lean.

## Rephasing along one momentum line

Fix a real direction $u$ with $\rho(u)=1$ and a starting momentum $k$. Work on finite relative profiles of word orbits, whose infimum defines the energy by the [form construction](../critical-field/breakup.md#operators-and-the-escape-threshold). For the momentum $k+t u$ use the usual phase for $k$ and the following scalar center for $t$,
$$
 \lambda=\log 44,\qquad
 X(S)=\lambda^{-1}\log\sum_{x\in S}e^{\lambda u\cdot x},
 \qquad p_S(x)=e^{\lambda(u\cdot x-X(S))}.
$$
Here $S$ is the nonempty support of marked centers. Translation by $a$ adds $u\cdot a$ to $X$, so this is a diagonal rephasing of the fibers. The phase change on an actual transition is $t$ times the difference in $X$ between its two embedded supports, up to sign. Use the same profile in this gauge throughout the line. Its expectation $F(t)$ is a finite trigonometric sum with real frequencies.

Terms preserving $S$ have zero second derivative. Orient each remaining term as an opening from $S$ to $S'=S\cup\{x+h\}$ with actor $x$ and nearest-neighbor step $h$. The reverse term is its adjoint. Only transfer from the actor ring to this initially empty bridge can add a mark, since the neighbor ring is in the alternating reference. The transition on the internal coordinates is a restriction of $(b_j+b_{j+1})/2$ followed by putting a particle on the bridge. Its norm is at most $1/\sqrt2$ by the two-site matrix. One may sum over all spectator and ring modes before this estimate. Fixed support sets have trivial translation stabilizer. We therefore sum over representatives of the triples $(S,x,h)$ up to common translation, retaining all coincidences of output support orbits.

## Orthogonal incoming leaf projections

For $y=x+h$ write $c=44^{u\cdot h}$, $p=p_S(x)$, and $p'=p_{S'}(y)$. The larger support is charged at the **new endpoint**. Then $p'=cp/(1+cp)$ and $\lambda(X(S')-X(S))=\log(1+cp)$. With $\phi(z)=\log^2(1+z)\sqrt{1+z}$,
$$
 \frac{|X(S')-X(S)|^2}{\sqrt{pp'}}=
 \frac{\phi(cp)}{\lambda^2 p\sqrt c}\le \frac{\phi(c)}{\lambda^2\sqrt c}.
$$
Indeed $\phi(z)/z$ increases on $0<z\le44$. Differentiation reduces this to $4z\ge(2+z)\log(1+z)$. The difference has second derivative $-z/(1+z)^2$, vanishes at zero and is positive at 44.

Put $G(w)=\phi(e^w)e^{-w/2}$. This function is increasing and convex. With $a=\log(1+e^w)$, write $G(w)=g(a)$ where $g(a)=a^2/\sqrt{1-e^{-a}}$. The inner function is increasing and convex, and for $a>0$
$$
 \frac{g'}g=\frac2a-\frac{1}{2(e^a-1)}>0,\qquad
 \frac{g''}g=\frac{2}{a^2}-\frac{2}{a(e^a-1)}+
 \frac{2e^a+1}{4(e^a-1)^2}>0 .
$$

Write $v_S$ for the profile in the coordinates of support $S$. The opening lands in $\Pi_{y,-h}$, the projection onto states at $S'$ with ring $y$ in the alternating mode and its **only** occupied incident bridge pointing toward $x$. For each opening and its adjoint together the absolute contribution to $\tfrac12 F''(t)$ is bounded by
$$
 \frac{1}{\lambda^2\sqrt2}
 \left(G(\lambda u\cdot h)\sqrt{p_S(x)}\,\|v_S\|\right)
 \left(\sqrt{p_{S'}(y)}\,\|\Pi_{y,-h}v_{S'}\|\right).
$$
Apply Cauchy–Schwarz across all openings. For each smaller support and actor there is at most one larger support per direction. Since $\sum_{x\in S}p_S(x)=1$, the sum of squares of the first factors for a unit profile is bounded by $\sum_h G(\lambda u\cdot h)^2$. For each larger support and new endpoint $y$, the six possible projections are mutually orthogonal. Each possible direction determines the actor and the smaller support uniquely, also up to translation. The sum of squares of the second factors is thus at most one.

The sum of $G^2$ is convex in $u$. At every vertex of the hexagon $\rho(u)\le1$ the six projections are two copies each of $1,0,-1$. Hence
$$
 \frac12 |F''(t)|\le \frac{\sqrt{\sum_h G(\lambda u\cdot h)^2}}{\lambda^2\sqrt2}
 \le \frac{\sqrt{G(\lambda)^2+G(0)^2+G(-\lambda)^2}}{\lambda^2}<1.025 .
$$
[Rational arithmetic](grid.py) checks the constants using upper and lower bounds on logarithms.

## Passing to the infimum

Subtract $1.025t^2$ from each expectation to get a concave function on the line. A pointwise infimum of concave functions is concave. Hence $g(t)=E(k+tu)-1.025t^2$ is concave. When $k=k_*$ is a minimum, for $s,t>0$,
$$
 \frac{g(t)-g(0)}{t}\le \frac{g(0)-g(-s)}s\le 1.025s.
$$
Letting $s$ decrease to zero proves (1). For the grid estimate one can also take the minimum first on finite sets of word orbits and then pass to the infimum. This avoids any attainment assumption for a general compression.

Divide each grid square by the diagonal joining its lower left to its upper right. All three edges of each triangle have $\rho$-length $2\pi/N$. In barycentric coordinates some vertex has weight at least $1/3$. The distance to it is at most $(2/3)(2\pi/N)$ by the triangle inequality. Apply (1) and use $1.025(4\pi/3)^2<18$.

Run `python3 -B research/strict-addition/grid.py` from the repository root to check the numerical inequalities.

## Sharper relative localization

The preceding bound took absolute values for the block of each support, actor and opening, including its adjoint. Write $A$ for the oriented block on each such transition, including its phase. For a coordinate $Z$ of the support define
$$
 \mathcal B(Z)=2\sum_{\rm openings}
 |\langle v_{S'},A v_S\rangle|\,|Z(S')-Z(S)|^2.
$$
The proof gives $\mathcal B(X_u)\le2.05\|v\|^2$ for the center $X$ of any direction with $\rho(u)=1$. This also holds on finite plane vectors without taking translation orbits. It bounds any further scalar multiplier of modulus at most one on the individual summands.

Use $P=\sum_{u=\pm e_1,\pm e_2}X_u$ with $e_i$ the coordinate unit vectors. Then $\mathcal B(P)\le 4\sum_u\mathcal B(X_u)\le 32.8\|v\|^2$. We still have
$$
 \operatorname{diam}_\infty S\le P(S)\le
 2\operatorname{diam}_\infty S+4\log|S|,\qquad
 |\Delta P|\le4\log(45)/\log(44)<8 .
$$
Thus [the relative localization proof](localization.md#weighted-eigenvectors) works with $J=33$ in the weighted estimates, including $\eta=\min(1/8,\sqrt{\sigma/(16J)})$ in $b_D$. Keep the same exterior radius and $L$ as in that proof. The localization identity there is grouped by the above blocks **before** taking absolute values. Each cutoff and its difference are scalar on each support. In the weighted step apply the bound to $g_N\psi$, and in the final cutoff step to the vector restricted to $P>D-9$. The form-domain argument uses only the quadratic estimate on these vectors. For the small-$D$ fallback, $A_D\le2$ from one ring with two nonadjacent occupied sites, so $J/2$ suffices. The estimate does not assert that the entrywise absolute row sums themselves have improved.

## The cost of putting the excitation in a fixed box

Denote by $A^{\rm box}_{m+1}$ the [fixed-square minimum](../critical-field/second_order.md) for one excess on $m+1$ centers per side with exterior bridges empty. For integers $m>2D$ we have
$$
 0\le A^{\rm box}_{m+1}-e_1\le
 J b_D+\frac{2.05\pi^2}{(m-2D)^2}.
$$

Indeed take a finite plane test with relative diameter at most $D$. Such tests attain the infimum $A_D$ in the limit by applying phased translations of finite relative profiles over growing squares. For $i=1,2$ let $Y_i=(X_{e_i}-X_{-e_i})/2$. This lies between the coordinate extremes by comparing the two exponential sums term by term. Also $\sum_i\mathcal B(Y_i)\le\frac12\sum_u\mathcal B(X_u)\le4.10\|v\|^2$.

Use the $L^2$-normalized product of the two Dirichlet ground sines on $[D,m-D]^2$, extended by zero and denoted by $w$. Multiply each component by $w(Y(S)-z)$ and integrate over $z\in\mathbb R^2$. The integrated squared norm is unchanged. Each localized vector fits in $z+[0,m]^2$, hence in a translate of the fixed lattice box. All occupied bridges have both endpoints inside it. The two partial derivatives of $w$ are orthogonal and each has norm $\pi/(m-2D)$. Integrating along a segment therefore gives
$$
 \int |w(Y'-z)-w(Y-z)|^2\,dz
 \le \pi^2 |Y'-Y|^2/(m-2D)^2.
$$
The integrated energy differs from the original by the localization identity, with one half of the squared difference for each ordered transition. Its increase is bounded by $\pi^2\sum_i\mathcal B(Y_i)/(2(m-2D)^2)$. Take the infimum, then apply the relative enclosure. With $D=\lfloor\sqrt m\rfloor$ this implies
$$
 \limsup_{m\to\infty}m^2(A^{\rm box}_{m+1}-e_1)\le 2.05\pi^2<21 .
$$
This last constant bounds an asymptotic coefficient. It gives no claim that the same coefficient suffices at a particular finite size.
