# A smaller spatial error from the width of the failure region

Use the [one-excess square](README.md) of side $s-3$ coarse centers at unit exchange with **no cutoff on marks**. Put $K=2^{25}\Gamma$, $v=s/K$. For every integer $s$ with $v>178000$,
$$
 \boxed{\qquad 0\le A_{s-3}-e_1\le
 \frac{2.04}{v^2(1-178000/v)^3} .\qquad} \tag{1}
$$
In particular, for $s\ge 2^{45}\Gamma$ the error is at most $3.57(K/s)^2$. This improves both the sufficient side and the coefficient in the [single-line estimate](README.md). Neither estimate uses a breakup gap. The value of $\Gamma$ in the available counting argument still makes these sizes impractical. This is a research proof outside Lean.

The improvement comes from counting a whole strip near a cut as a single event. A failure of the local color test forces a hexagon of failures at the larger radius. Paying separately for each line across the same hexagon loses much of this information. We also have to count the small contributions from distant marks in the smooth cutoff. Sampling extra centers outside the strip does that without charging the total number of marks.

## A local estimate on an arbitrary set

For any finite set $Q$ of centers let $M_Q,D_Q$ be the **indicators** of at least one mark or at least one physical defect $D_x$ in $Q$, respectively. Here $D_x$ tests a ring count different from one or an occupied touching bridge. Write $H_Q=\sum_{x\in Q}H_x$ for the sum of the six triangle costs at each such actor. For every $b>0$,
$$
 M_Q\ \preceq\ 2(1+b)H_Q+(2+1/b)D_Q . \tag{2}
$$

To see this, on $D_Q=0$ each ring in $Q$ is singly occupied with all touching bridges empty. At each actor $x\in Q$ project the output of each triangle removal sum onto the event that this ring is vacant, all other rings in $Q$ are singly occupied and all bridges touching $Q$ are empty. Write this output as $a+d$, separating the two ring removals from the bridge removal.

The ring part $a$ comes exactly from input with $D_Q=0$. The sum of its squared norms over the six directions is the quadratic form with matrix $2I+$ adjacency of the six-cycle on the single ring. Its kernel is the alternating line and its smallest positive eigenvalue is one. Summing over actors therefore bounds the probability of a mark with $D_Q=0$ from above. The input of $d$ must have a unique vacant ring in $Q$ at $x$ and a unique occupied touching bridge in the specified direction. These events for distinct actor-direction pairs are disjoint, even for bridges internal to $Q$. The sum of $\|d\|^2$ is at most $\langle D_Q\rangle$. Finally $\sum\|a+d\|^2\le2\langle H_Q\rangle$. Use $\|a\|^2\le(1+b)\|a+d\|^2+(1+1/b)\|d\|^2$ and add the probability of $D_Q=1$. This proves (2), also for entangled inputs.

## The cut and its sampled strip

Use $d_z,X_z,g_z,c=\sqrt{44},\kappa=44^2$ from [the moving grid](README.md#the-moving-grid), with width $w>0$. Given $0<t\le1$, put
$$
 r=\lceil5+2wt\rceil,\qquad \ell=2r+1\le 13+4wt .
$$
For each fine grid line on either axis, take its strip of transverse distance at most $r$. Include all centers there in a set $Q$ for that line. Outside the strip, at distance $j\ge1$ from it, include each center independently with probability $10 c^{-j}/\kappa$. Use independent choices for distinct lines. Restrict to the finite union of possible marked centers of the test vector. The other actors annihilate the test. One can first truncate the family of lines and use increasing limits.

For a fixed marked support with $g_z<t$,
$$
 \sum_x c^{-d_z(x)}>c^{-1-2wt}
$$
where the sum is over the marks. If any strip meets the support there is a certain hit. Otherwise assign each mark to a nearest grid line. The sum of the corresponding inclusion probabilities exceeds $10c^{r-1-2wt}/\kappa\ge10$. Thus the chance of some hit is at least $1-e^{-10}\ge19999/20000$. This argument takes place on ring-basis supports. The random sets are independent of the input and only serve to estimate the lost mass. They do not change the multiplier or its localization cost.

## Counting physical defects in the strips

Apply (2) with $b=100$. For one axis, summing over **all** integer line positions, the expected energy term before its coefficient is
$$
 \left(\ell+\frac{20}{\kappa(c-1)}\right) E .
$$
Indeed each actor lies in $\ell$ strips and there are two strips at each positive distance. Averaging over grid offsets will divide the sum by $s$.

For the $D_Q$ term measure physical occupations. Use the [smaller-radius exceptional set](sharper.md#exceptional-vertices-at-a-smaller-radius) with $T=\tau/2+1$, $\tau=2^{20}$. The symbols $f,z_0$ below denote expected counts of failures at $\tau$ and of switches plus ambiguities. We distinguish $z_0$ from the grid offset $z$. Set
$$
 h=\tau-T=2^{19}-1,\qquad V=1+3h(h+1).
$$
A failure at $T$ forces failure at $\tau$ throughout the ball of radius $h$ by ball inclusion. Its [exact volume](https://github.com/DiscreteAlias/kagome-plateau/blob/134660152fe7447650a9f17acf45048b853a271c/lean/Kagome/Color/Volume.lean) is $V$ on sufficiently large tori. Both fine coordinates vary by at most $h$.

Charge one for every strip with an exception at distance at most 64. If it is a failure at $T$, the strip enlarged by $64+h$ contains at least $V$ failures at $\tau$. Otherwise use the switch or ambiguity directly. Summing in one axis costs at most
$$
 (\ell+128+2h)f/V+(\ell+128)z_0
$$
in expectation. This uses multiplicities of translated strips, with no separation assumption on the exceptions.

Except on the vanishing event of a complete nonexceptional line with nonexterior winner, a remaining strip has no $D_x=1$ inside it. For any $D_x=1$ outside, the straight transverse path to its nearest boundary line must encounter an exception. Otherwise the constant winner along the path and that entire line would differ from the exterior color. The path length is $j\ge65$. For a given exceptional vertex and fixed $j$, at most $2j$ start-and-strip pairs can use it, with $j$ possible positions before the clean endpoint on each side. Each starting center is sampled with probability $10c^{-j}/\kappa$. A union bound gives the additional cost
$$
 \frac{20}{\kappa}(f+z_0)\sum_{j\ge65}j c^{-j}.
$$
For rigor first use finitely many line positions. Take the torus sufficiently large for all paths, strips on the transverse axis and finite enlargements in question, using complete lines in the longitudinal direction. Pass to the torus limit with the uniform estimates for $f,z_0$ and then increase the finite family. This also handles the exceptional event.

## Retained mass and the optimized width

Write $u=2^{-200}$, $F=(2^{63}+2^{92}u)/(1-2^{-26})$ and $Z=2^{-99}F+2^{19}u$. By the [counting inputs](sharper.md#retaining-the-counting-inputs) we may use $E\le u\Gamma E$, $f\le F\Gamma E$ and $z_0\le Z\Gamma E$. Combining both axes gives
$$
\begin{aligned}
 A&=2[202u+2.01(F/V+Z)],\\
 B_0&=2\left[\frac{4040u}{\kappa(c-1)}
 +2.01\left((128+2h)F/V+128Z+
 \frac{20(F+Z)}{\kappa}\sum_{j\ge65}j c^{-j}\right)\right],\\
 \Pr(g_z<t)&\le\frac{20000}{19999}\frac{\Gamma E}{s}(A\ell+B_0).
\end{aligned}
$$
The probability now averages the offset and the ring-basis measurement. Integrate against $2t\,dt$ and take a sequence of unit principal ground vectors with energies tending to $e_1\le0.1261$. For fixed $s,w$ the limiting lower bound for the mean squared retained norm is
$$
 1-\frac{20000}{19999}\frac{0.1261\,\Gamma}{s}
 [(13+8w/3)A+B_0]\ \ge\ 1-\frac{178000+0.451w}{v}.
$$
The [same opening cost and charge argument](README.md#cost-of-varying-the-cutoff) bound the error times this mass by $1.481/w^2$. Choose $w=2(v-178000)/(3\cdot0.451)$, which leaves at least $(1-178000/v)/3$ mass. Since $1.481\cdot27(0.451)^2/4<2.04$, this proves (1).

Run `python3 -B research/line-cuts/windows.py` from the repository root for the rational checks.
