# How far must a single excess spread in mark count?

For the spin-$1/2$ kagome Heisenberg saturation cost $H$ at unit exchange, use the plane crystal and the [orthogonal mark basis](../expanded-packet/README.md). Work in charge one. The following bounds allow **arbitrarily many marks on the input state**.

| Normalized input | Probability of at least three marks | Probability of at least four marks |
|---|---:|---:|
| Energy at most $0.1261$ | $>5.02\%$ | $>0.415\%$ |
| Lower limit along any sequence approaching $e_1$ | $>15.20\%$ | $>1.598\%$ |

The first row also holds for mixtures. The second uses the [variational upper bound](../pair-response/README.md) and holds separately in any momentum fiber with infimum at most $0.1261$. No eigenvector hypothesis is needed.

The improvement over [the two-mark estimate](../lower-response/opening.md) uses a squared operator with interference between different parents, and a joint three-mark response after charging for the fourth opening. These estimates still allow a sequence with most of its weight far above four marks. They leave a competitive unconditional lower bound on $e_1$ and the sign of $e_1-W$ open.

## Three operator inequalities

Let $P_i$ project to exactly $i$ marks, $K_i$ be the compression through $i$ marks and $C_{ij}=P_j H P_i$, extended by zero on lower grades. All prices below are in physical energy units with decimal numbers exact. We prove

$$
\begin{aligned}
  (K_2-.1261 I)^2 &\succeq .1605 C_{23}^* C_{23},\\
  K_2(K_2-.184 I) &\succeq .1745 C_{23}^* C_{23},\\
  K_3 &\succeq .1419(P_1+P_2)+.15P_3+.24 C_{34}^* C_{34}.
\end{aligned} \tag{1}
$$

* [Squaring the first two rows](square.md) uses the exact difference of the two parent amplitudes for each two-parent path with two occupied bridges. A single matrix at the common center tests all fifteen differences together.
* [Charging the fourth opening](triple.md) counts all competing parents at four marks. Each three-mark return retains the simultaneous response of its incident pairs before splitting it among them.

By compression $K_2\succeq .1419 I$, so the second line also implies $K_2\succeq .184 I$ by the spectral theorem. Each finite-grade block is bounded and one triangle changes mark count by at most one. The operator tests first hold on finite plane sums. They hold in each momentum fiber by taking translates of a finite fiber test in growing squares with its translation phases and dividing by the volume. Each finite profile connects to finitely many translates, including for products of two blocks, so the boundary error vanishes.

## Minimizing sequences

Set $p_i=\|P_i\psi\|^2$, $r=p_1+p_2$ and $e_*=.1261$. For a minimizing sequence with energy tending to the bottom $e\le e_*$, write $x_j=P_{\le j}\psi$. Then for $j=2,3$,

$$
 (K_j-e)x_j=-C_{j,j+1}^*P_{j+1}\psi+o(1)
$$

in norm. Indeed Cauchy–Schwarz for the positive form $H-e$ gives an error tending uniformly to zero against unit vectors through grade $j$. The bounded compression gives the uniform bound on their form.

For $j=2$, $(K_2-e)^2\succeq (K_2-e_*)^2$ and $K_2-e$ is positive invertible. Conjugating (1) by its inverse bounds $\|(K_2-e)^{-1}C_{23}^*\|^2$ by $1/.1605$. For $j=3$ pair the equation with $x_3$ and bound the right side by $v\sqrt{p_4}+o(1)$ with $v=\|C_{34}x_3\|$. Since $v\sqrt{p_4}-.24v^2\le p_4/.96$, every limiting probability tuple satisfies

$$
 \boxed{p_3\ge .1605 r,\qquad p_4\ge .96(.0158 r+.0239 p_3).} \tag{2}
$$

Write $t=.1605$ and $u=.96(.0158+.0239t)$. Then $1-r\ge(t+u)/(1+t+u)$. Also $p_4\ge u(r+p_3)/(1+t)$ since $.0239>.0158$ and $p_3\ge tr$. Thus $1-r-p_3\ge u/(1+t+u)$. Applying these inequalities along convergent subsequences gives the second row of the table.

## All states below the energy threshold

Let $E=\langle H\rangle$, $K=K_2$, $C=C_{23}$, $x=x_2$ and $y=P_3\psi$. Positivity gives

$$
 E\ge\|K^{1/2}x+K^{-1/2}C^*y\|^2 .
$$

Apply $H\succeq0$ to $\psi-x-K^{-1}C^*y$ to see this. For $0<\lambda<\alpha=.184$, subtract $\lambda\|x\|^2$ and minimize the right hand side over $x$. The result is

$$
 E-\lambda r\ge
 -\lambda\langle y,C[K(K-\lambda)]^{-1}C^*y\rangle
 \ge -\lambda p_3/.1745.
$$

The second line of (1) justifies the last step by conjugation. Taking $\lambda\uparrow\alpha$ gives $E\ge\alpha r-\beta p_3$ with $\beta=\alpha/.1745$.

Next apply positivity to $\psi-s x_3$ at $s=.9$. Using (1) and completing the square in $\|C_{34}x_3\|$ gives
$$
 E\ge A r+B p_3-D p_4,\qquad
 (A,B)=(2s-s^2)(.1419,.15),\qquad D=\frac{s}{.24(2-s)}.
$$
These two affine lower bounds pass to mixtures and to the closed energy form. For $E\le e_*$ and $r_3=r+p_3$, use $p_4\le1-r_3$. The first inequality gives $p_3\ge(\alpha r-e_*)/\beta$ or equivalently $p_3\ge(\alpha r_3-e_*)/(\alpha+\beta)$. Substitute each in the second inequality using $B>A$ to obtain

$$
 r\le\frac{e_*+D+(B+D)e_*/\beta}{A+D+(B+D)\alpha/\beta},\qquad
 r_3\le\frac{e_*+D+(B-A)e_*/(\alpha+\beta)}{A+D+(B-A)\alpha/(\alpha+\beta)} .
$$

These yield the first row. The estimates constrain mass *above* a cut. In particular they do not assert a positive lower bound on $p_4$ alone for every low-energy trial.

## Verification

From the repository root, run

```sh
bash research/matrix-response/run.sh
```

Use 64-bit Linux, Bash, GNU C++17 with signed 128-bit arithmetic, Python 3.10 or newer, NumPy and SciPy, with assertions enabled. The [replay](replay.log) reconstructs all matrices from scratch. Floating point proposes coefficients and integer tests decide acceptance. The reported proposal residuals can vary across numerical libraries. The analytic reductions require mathematical review. These results are outside Lean and used AI assistance.
