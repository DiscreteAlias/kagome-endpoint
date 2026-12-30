# Exponential convergence in relative diameter

At the Heisenberg point let $e_1$ be the one-excess energy on the full plane. Keep every nonempty charge-one word whose marked centers fit in **some** coarse square of side $D+1$ centers. The square can translate independently for each word. Let $A_D$ be the bottom of this compression, minimizing over momenta. At fixed momentum there are finitely many orbits.

There are computable $C,c>0$ such that
$$
 \boxed{\qquad A_D-C\exp(-cD)\le e_1\le A_D .\qquad}
$$
The estimates below give one choice. The constants are exceptionally conservative. This supplies convergence of a lower bound, with no useful decimal precision at current sizes. The [fixed box](../critical-field/second_order.md) pins the entire disturbance inside one box and has an additional cost of localizing the translation.

The proof uses [strict particle addition](README.md) and a smooth choice of center for a finite set. It also gives exponential tails for every lowest eigenvector in a minimizing momentum fiber. We make no assumption about uniqueness or curvature of the dispersion.

## Smooth coordinates for an unbounded number of marks

Use the coarse coordinate lattice. Put $U=\{(1,0),(-1,0),(0,1),(0,-1)\}$. For a nonempty marked set $S$ use
$$
 L_u(S)=\log\sum_{x\in S}\exp(u\cdot x),\qquad
 P(S)=\sum_{u\in U}L_u(S),\qquad
 X(S)=(L_{(1,0)}(S),L_{(0,1)}(S)).
$$
Then $X$ translates with the set, $P$ is translation invariant and
$$
 \operatorname{diam}_\infty S\le P(S)\le
 2\operatorname{diam}_\infty S+4\log |S|.
$$

Consider a nonzero transition of a triangle with acting center $x$. Both supports contain $x$. Only a neighbor of $x$ can be added or removed. Put $p_u(x)=\exp(u\cdot x-L_u(S))$ on the starting support. For either change,
$$
 |\Delta L_u|\le \log(1+\exp(1))<2,\qquad
 |\Delta L_u|\le 12p_u(x).
$$
For addition use $\log(1+y)\le y$ on the ratio to the old sum. For deletion use the ratio to the remaining sum, which is at least the old sum divided by $1+\exp(1)$ because $x$ remains. Thus the factor $\exp(1)(1+\exp(1))$ suffices.

In a momentum fiber let $H_{ww'}$ denote the entries of the charge-one operator. Each actor contributes absolute row sum at most 306, counting translated matches before summing. Summing the probabilities $p_u(x)$ first gives the uniform estimates
$$
 |\Delta P|\le8,\qquad
 \sum_{w'}|H_{ww'}|\,|\Delta P|^2\le
 8\cdot306\cdot48=117504=:J. \tag{1}
$$
They also hold for columns. This uniformity matters because the number of marks has no fixed bound.

As in the [momentum argument](../critical-field/breakup.md#no-missing-momentum-at-the-minimum), one may use the center $X$ in the phase of each actual transition. This changes the fiber basis by a diagonal phase. For two real momenta $k,k'$ the difference of the rephased operators has norm at most
$$
 7344\,\|k-k'\|_\infty .
$$
Indeed the absolute phase change is at most $\|k-k'\|_\infty (|\Delta L_{(1,0)}|+|\Delta L_{(0,1)}|)$. The row and column bounds give $306\cdot24$ by the Schur test. This first bounds the difference on finite tests and then gives a bounded perturbation of the closed forms. In particular the bound also holds for the finite compressions. The same argument for the power series of the phase gives a locally analytic bounded perturbation in this gauge, since each individual $|\Delta L_u|<2$. The basis need not be periodic in $k$.

## A uniform exterior bound

Set $\sigma=\min(\beta,\delta_2)$ using [the increment estimate](README.md#consequences-for-breakup). Every global breakup channel has bottom at least $e_1+\sigma$. We give an explicit exterior radius that grows only polynomially in the inverse gaps. This version uses global channel bounds, so we can cut in the plane before transferring to a fiber.

Take finite plane vectors of charge one supported on words with $M\le t$ and $d=\operatorname{diam}_\infty S>D_0\ge16t$. For each of the two coordinate axes $a$ and integer $j$, give the cut at $j+1/2$ the weight
$$
 h_{a,j}(S)=\mathbf1_{\{\min x_a\le j<\max x_a\}}
 \left(\min_{x\in S}|x_a-j-1/2|-1\right)_+ ,
$$
where the extrema are over $S$. Normalize these weights together to give a unit vector of multipliers $\chi(S)$. On a longest axis there are $d$ cuts. At least $d/2$ are at distance at least $d/(8t)$ from every mark, by excluding at most $d/(4t)+1$ per mark. Thus $\|h(S)\|_2\ge d^{3/2}/(16\sqrt2 t)$.

On a transition, every entry changes by at most one by the neighbor rule. A newly exposed extreme cut has weight zero. The two index intervals on either axis are nested and together the axes use at most $2(d+1)\le4d$ indices. Normalizing therefore costs at most
$$
 \|\chi(S')-\chi(S)\|_2\le
 2\|h(S')-h(S)\|_2/\|h(S)\|_2 \le100t/d.
$$

For one cut with positive weight the word splits uniquely into two nonempty parts. No marked center borders the cut. Send those parts to the two independent planes, retaining their actual positions. This map is isometric on the selected words. Matrix elements between them agree with the two-copy sum, since each active triangle is on one side, cannot reach the other and leaves both charges unchanged. Different charge splits are orthogonal. Thus every cut vector costs at least $e_1+\sigma$ per mass. By the partition identity and the absolute row sum bound $306t$, the cost of the original vector is at least $e_1+\sigma-2\cdot10^6 t^3/D_0^2$ per mass. The estimate transfers to each momentum by using phased translations in growing squares for a finite relative test. Grade and diameter are unchanged, and the fraction of boundary terms vanishes for that fixed test.

Choose an even integer $t\ge2$ and $D_0\ge16t$ so large that
$$
 \beta\sqrt{t/2}\ge28,\qquad
 27\pi^2/t+2\cdot10^6 t^3/D_0^2\le\sigma/2 .
$$
Here $\sigma<1$ and $e_1\le27$. Use the [two grade multipliers](../critical-field/breakup.md#operators-and-the-escape-threshold) that change angle from zero to $\pi/2$ between grades $t/2$ and $t$. On vectors supported off $\{M\le t,\ \operatorname{diam}_\infty S\le D_0\}$ the low part obeys the preceding cut estimate. The high part costs at least 28, and the grade localization adds at most $27\pi^2/t$ to the error. Thus $H-e_1\succeq\sigma/2$ on this exterior. The estimate extends by form closure, subtracting the projections onto the finitely many excluded word orbits in approximating sequences. In particular it holds for vectors supported on $P>L:=2D_0+4\log t$.

## Weighted eigenvectors

Fix a minimizing momentum and a normalized lowest eigenvector $\psi$, which exists by strict addition and the breakup result. For bounded real Lipschitz functions $f$ of $P$,
$$
 \langle f\psi,(H-e_1)f\psi\rangle
 =-\frac12 \sum_{w,w'}(f(w)-f(w'))^2
       \operatorname{Re}(\overline{\psi_w}H_{ww'}\psi_{w'}). \tag{2}
$$
For domain details apply the finite partition identity to $f/B$ and $\sqrt{1-f^2/B^2}$ with $B>\|f\|_\infty$. Both are Lipschitz in $P$, so (1) bounds the error by a constant times the squared norm. Positivity and completion show that $f$ preserves the form domain. Test the form eigenvector equation against $f^2\psi$ and pass to (2) by the same bound.

Take $\eta=\min(1/8,\sqrt{\sigma/(16J)})$ and $g_N=\exp(\eta\min\{(P-L)_+,N\})$. Use $f=g_N-1$. On a transition
$$
 |g_N(w)-g_N(w')|^2\le
 2\eta^2|\Delta P|^2 g_N(w)g_N(w')
$$
by $2(\cosh x-1)\le2x^2$ for $|x|\le1$. Using (1), (2) and the exterior bound,
$$
 (\sigma/2)\|(g_N-1)\psi\|^2
 \le J\eta^2\|g_N\psi\|^2
 \le (\sigma/8)(1+\|(g_N-1)\psi\|^2).
$$
Thus the left norm squared without its prefactor is at most $1/3$. Monotone convergence gives $\|\exp(\eta(P-L)_+)\psi\|^2\le3$.

## The lower enclosure

For an integer $D\ge L+9$, take $f=\min(1,(D-P)_+)$ in (2). This retains only words of diameter at most $D$. Both endpoints of every transition where $f$ changes have $P>D-9$. The mass there is at most $b_D=3\exp(-2\eta(D-9-L))$. By (1) the numerator in (2) is at most $Jb_D/2$, and $\|f\psi\|^2\ge1-b_D$. For $b_D\le1/2$ this proves

$$
 0\le A_D-e_1\le J b_D .
$$

For smaller $D\ge0$ the same last expression with the formula for $b_D$ also works, since $A_D\le27$ from a single two-particle ring and $J b_D\ge J/2$ there. This is a finite lower test. If only a momentum grid of covering radius $\epsilon$ in sup norm is used, subtract another $7344\epsilon$ from the minimum of certified grid lower bounds. Equivalently the finite matrices can be evaluated with an ordinary lattice anchor, where their phases use integer shifts.

A [sharper momentum and box estimate](grid.md) uses the orthogonality of incoming leaves. It gives a grid error below $18/N^2$, replaces the weighted localization constant by 33 with a modified center, and controls the leading fixed-square cost.
