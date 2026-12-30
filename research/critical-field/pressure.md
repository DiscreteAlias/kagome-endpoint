# How to distinguish a collective threshold from a magnetization jump

This is a variational argument for the Heisenberg point, outside the Lean proofs. Write $H$ for the saturation cost at exchange one, $N$ for the down-spin number and $V$ for the number of physical spins. At field $h=3-\mu$, the energy relative to the crystal line is

$$
H-\mu R,\qquad R=N-V/9.
$$

Take $\mu\ge0$. Define the pressure $p(\mu)$ as the limiting energy gain per spin over that line on square tori of side $L=3(n+3)$, so $p_L(\mu)=-\min\sigma(H-\mu R)/V$. We prove existence of this limit below. The bulk agreement width is $W=\sup\{\mu\ge0:p(\mu)=0\}$.

## Finite boxes and main conclusions

Use the [ring and bridge geometry](../../physics/Kagome/Endpoint/RingGeometry.lean). The coarse lattice is triangular with positive steps $(1,0),(0,1),(-1,1)$. A box has $b\times b$ coarse centers. Include all their ring sites and all bridges internal to the box. Freeze every crossing bridge to vacuum, keeping the facing triangle on the box side with this restriction. Write $A_b(r)$ for the minimum saturation cost with $b^2+r$ particles. Use $+\infty$ in absent sectors. The crystal has $A_b(0)=0$. Count $9b^2$ spins per box in densities, including the appropriate share of frozen sites. Define

$$
p_b(\mu)=\max_r\frac{\mu r-A_b(r)}{9b^2},
\qquad
q_b=\frac{4b-1}{9b^2}.
$$

The maximum includes zero. Negative $r$ cannot improve it. The following formulas concern the unrestricted model.

1. For $0\le\mu\le 5$ the finite pressure error obeys
   $$
   0\le p(\mu)-p_b(\mu)\le q_b\frac{1+\mu}{3}.
   $$
   In particular $7q_b/18$ suffices up to $\mu=1/6$.
2. With $\varepsilon_r=\varepsilon(r,1)$ the plane cost at fixed excess,
   $$
   W=\inf_{b,\ r>0}\frac{A_b(r)}r
    =\inf_{r>0}\frac{\varepsilon_r}r
    =\lim_{r\to\infty}\frac{\varepsilon_r}r .
   $$
3. Put $J=p'_+(W)$. The magnetization drop as a fraction of saturation is $2J$. The entire jump can be recovered with a fixed surface allowance,
   $$
   J=\lim_{b\to\infty}\max\left\{\frac{r}{9b^2}:r\ge0,\quad A_b(r)-Wr\le 2b\right\}.
   $$
   Thus a positive jump is equivalent to the existence of $\delta>0$, a finite constant $C$ and arbitrarily large $b$ with $r\ge9\delta b^2$ and $A_b(r)-Wr\le Cb$.

The last test needs extensive charge. Even a strict improvement $\varepsilon_2/2<\varepsilon_1$ would on its own settle only the strict inequality $W<\varepsilon_1$. At the lower edge the cost of a single extra spin flip relative to the line is then $\varepsilon_1-W>0$. Identifying the minimizing charge or proving a jump would require more information.

## A cut with a state-dependent error

In occupation variables write $n_i$ for the occupation of spin $i$ and $X_{ij}$ for the exchange of $10$ and $01$, zero on the other two configurations. The triangle rule for $2H$ has diagonal $j^2$ at $j$ occupied sites and unit exchange entries. Each spin lies in two triangles and each bond in one, so

$$
H=N+\sum_{\langle ij\rangle}(n_i n_j+X_{ij}/2).
$$

Reset a set of cutting bridges by tracing them out and tensoring vacuum. This works for arbitrary entangled inputs. Each triangle has one bridge in this tiling, so no bond joins two cut sites. The increase in the expectation of $H-\mu R$ is the expectation of the sum, over those cut sites, of

$$
D_i=(\mu-1)n_i-\sum_{j\sim i}(n_i n_j+X_{ij}/2).
$$

Average the entire tiling over translations and rotations of the torus. They act transitively on spins since the translations reach all unit cells and triangular-lattice rotations permute the three bond directions of the fine center lattice. Each transformed tiling uses its own ring color and axes, with unitarily identical box problems. If $q$ is the fraction of spins cut, the average increase is exactly

$$
q\sum_i\langle D_i\rangle
=q\langle (1+\mu)N-2H\rangle .
$$

The expected number discarded is $q\langle N\rangle$. The minimum triangle costs at counts $0,1,2,3$ are $0,0,3/2,9/2$. Summing the lower bound $3(j-1)/2$ over the $2V/3$ triangles gives $H\ge 3N-V$. Together with $H\ge0$ this yields $(1+\mu)N-2H\le (1+\mu)V/3$ for $0\le\mu\le5$. For all $\mu\ge0$ the cruder bound $(1+\mu)V$ suffices.

## Pressure and width

For $L$ divisible by $3b$, the boxes tile the torus exactly. Indeed the coarse-to-fine map is $(x,y)\mapsto(x-y,x+2y)$, so the inverse images of the period vectors are divisible by $b$. In each positive coarse direction the number of outgoing cut links per box is respectively $b,b,2b-1$, counting each link once. Thus $q=q_b$ for sufficiently large such tori.

For arbitrary compatible $L$ and fixed $b$, lift the coarse centers to a half-open fundamental parallelogram of the coarse periods. Keep the complete boxes of a regular grid lying in this parallelogram and put the remaining centers in singleton boxes. The remaining centers lie within $O(b)$ of its boundary of length $O(L)$, so their fraction is $O_b(1/L)$. Freeze all bridges between boxes. Again $q\to q_b$.

For a lower bound on $p_L$, tensor box optimizers, using the crystal in singleton boxes. Every triangle is accounted for once. This gives $\liminf_L p_L\ge p_b$. Conversely, cut a torus optimizer as above. The resulting cost is a sum of local box costs even when their joint state is entangled. The gain in each box is bounded by its volume times its pressure since its operator preserves the local particle number. Singleton corrections vanish at fixed $b$. The cut estimate gives $\limsup_L p_L\le p_b+q_b(1+\mu)$, with the sharper bound above for $\mu\le5$. Letting $b\to\infty$ proves existence and $p=\sup_b p_b$. In particular $p$ is convex and Lipschitz.

The pressure vanishes exactly when $\mu r\le A_b(r)$ for every box and $r>0$. Each box embeds into the plane with the reference crystal outside. Conversely any guarded finite change fits in a translated large box after filling out all rings and extending by the crystal. Thus $\inf_b A_b(r)=\varepsilon_r$. Placing finite trials far apart gives $\varepsilon_{r+s}\le\varepsilon_r+\varepsilon_s$, proving the limit formula by subadditivity.

## Recovering the jump

The positive plateau and the [one-excess trial](../../README.md) give $0<W<1/6$. A state with excess density $x$ has normalized magnetization $7/9-2x$. Convexity gives zero slope inside the plateau and right slope $J$ on entering the lower-field side. More explicitly, along any sequence of tori approaching the pressure at a fixed $\mu$, limiting optimal densities lie between the two one-sided derivatives by the variational inequality at nearby fields. As $\mu\downarrow W$ from above these squeeze to $J$.

For $\eta>0$ write

$$
D(\eta)=\sup\left\{r/(9b^2):r>0,\ A_b(r)/r<W+\eta\right\}.
$$

For $0<s<1$, the pressure formula gives $(1-s)D(s^2)\le p(W+s)/s\le D(s)$. Consequently $J=\lim_{\eta\downarrow0}D(\eta)$. This tests arbitrarily small energy error per excess. The next argument controls the error as a function of box size.

For a sector of a $b$-box put $x=r/(9b^2)$ and $g=(A_b(r)-Wr)/(9b^2)\ge0$. For every $s>0$,

$$
x\le p(W+s)/s+g/s. \tag{1}
$$

This gives $\limsup x\le J$ along every sequence with $g\to0$, proving one direction of the surface criterion.

For the converse, set $s_b=b^{-2}$ and choose tori divisible by $3b$ so large that $|p_L(W+s_b)-p(W+s_b)|\le b^{-4}$. Take a minimizing sector there and denote its density by $y_b$ and its cost per spin at $W$ by $e_b$. Then

$$
e_b=s_b y_b-p_L(W+s_b).
$$

We may also require $p_L(W)\le b^{-4}$, so $e_b\ge-b^{-4}$. Since $|y_b|\le1$, we have $e_b=O(b^{-2})$ and $\liminf y_b\ge J$. The torus version of (1) at each fixed $s$ gives $\limsup y_b\le J$.

Average the cut of these states at field parameter $W$, choose a uniform random box and measure its local number. The resulting sector variables $x,g$ satisfy

$$
\mathbb E x=y_b-q_b(1/9+y_b)\longrightarrow J,
$$

$$
\mathbb E g\le e_b+q_b\left((1+W)/9+(1-W)y_b-2e_b\right)
\le e_b+7q_b/18.
$$

The inequality allows the measured sector to be replaced by its minimum. Thus $\mathbb E g=O(1/b)$. Equation (1) gives $\mathbb E (x-J)_+\to0$ by first fixing $s$ and then sending it to zero. The limit of $\mathbb E x$ now gives $\mathbb E |x-J|\to0$.

Finally $\limsup\mathbb E[9bg]\le 14/9$. Markov's inequality gives probability bounded away from zero of $9bg\le2$, while $x$ concentrates at $J$. For $J>0$ there are therefore positive sectors approaching $J$ with $A_b(r)-Wr\le2b$ at every sufficiently large size. For $J=0$ the crystal suffices. This proves the claimed limit. The same proof permits any constant strictly larger than $4((1+W)/9+(1-W)J)$ in place of $2$.
