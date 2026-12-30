# When a collective instability forces a bound excitation

Consider the spin-$1/2$ Heisenberg point with the crystal as reference. This argument concerns **all** finite changes and has no bound on the number of marked centers. It is outside Lean. Write $e_r=\varepsilon(r,1)$ for positive integer excess $r$. Then

* $W<e_1$ if and only if some finite charge $p\ge2$ has an isolated eigenvalue below **all** breakup channels at a total momentum $k$, with energy per excess strictly below $e_1$.
* If $W<e_1$, such energies per excess can be taken arbitrarily close to $W$. Each strict comparison holds on an open set of momenta.
* If a finite charge attains $W$, its **least** such charge gives an isolated level at the edge. If none does, the approximating bound complexes must have unbounded charges.

Here an isolated level means an eigenvalue of finite multiplicity in the total-momentum fiber. Its wave function is square summable in the relative coordinates. Translation in the plane is still free. This does not identify the charge, the momentum, spontaneous symmetry breaking or a jump. The [pressure argument](pressure.md) gives $W=\inf_{r\ge1}e_r/r>0$ and a separate criterion for a jump.

## Operators and the escape threshold

Use the [orthogonal words and ordered two-copy construction](../matched-cutoffs/separation.md) with nonempty words, now with total charge $r>0$. Let $H^{(r)}(k)$ be the full fiber and $C_q(k)$ the bottom for two independent copies of charges $q$ and $r-q$ at the same **total** momentum. Use the Friedrichs extensions of the positive matrices on finite sums of word orbits. Positivity transfers from the plane by placing each finite sum in a growing translation window with the prescribed phases. The same argument and the Fourier transform in common translations identify the infimum over momentum with the plane infimum. Equivalently one can do this first on each bounded mark compression, then take the infimum over the compressions. All these variational statements use a form core by construction.

We claim
$$
 \inf\sigma_{\rm ess}(H^{(r)}(k))=\inf_{q\in\mathbb Z} C_q(k). \tag{1}
$$

For the upper bound, embed any finite channel trial as two groups of words separated by a sufficiently large horizontal shift. The [large-gap construction](../matched-cutoffs/separation.md#bottom-of-the-essential-spectrum) preserves the norm, phases and matrix elements and produces arbitrarily many mutually uncoupled orthogonal copies. Its argument is independent of $r$. The essential spectrum is therefore nonempty and its lower edge is at most each $C_q(k)$.

For the reverse bound, a vector can escape in diameter or in number of marks. We must control both. Write $M$ for the number of marks and $C=\inf_q C_q(k)$. Split the grades by $f_l=\cos\theta_l$, $g_l=\sin\theta_l$ where $\theta_l$ is zero through grade $t/2$, rises linearly to $\pi/2$ at $t$, then stays constant. Here $t$ is even. The [mark estimate](square_root.md) gives $H\succeq\beta\sqrt M$ and $\|H_{l,l+1}\|\le27(l+1)$. Each transition changes grade by at most one. For any finite unit vector the absolute difference between its energy and the sum of the energies of $f\psi,g\psi$ is bounded by
$$
 2\sum_{l<t} (1-\cos(\theta_{l+1}-\theta_l))\,27t\|\psi_l\|\|\psi_{l+1}\|
 \le 27\pi^2/t .
$$

The high part costs at least $\beta\sqrt{t/2}$ times its mass. Remove the finite set of orbits of grade at most $t$ and support diameter at most $2R(t-1)$. On its orthogonal complement the low part has energy per mass at least
$$
 \min_q C_{t,q}(k)-306t\,2^{t+1}/R^2
 \ \ge\ C-306t\,2^{t+1}/R^2 ,
$$
where $C_{t,q}$ uses one common cap $t$. This is the ordered partition estimate in the finite-cutoff proof. The local transitions preserve both fragment charges on cuts of positive weight, with no use of the value two. For large $t$ the high floor exceeds $C$. First let $R$ and then $t$ tend to infinity. The finite-coordinate exclusions pass to the form domain by subtracting the projections onto the excluded coordinates from approximating core vectors. The variational characterization of the essential bottom proves (1).

## No missing momentum at the minimum

Let $E_r(k)$ be the fiber bottom. For fixed $t$ the compressed bottoms are continuous in $k$ whenever the space is nonempty. An anchor chosen by ordering support sites can jump far on a local move. Instead, for each word $w$ use its signed center
$$
 X(w)=\frac1r\left(\sum_i (n_i-1)i+
              \sum_{\text{occupied bridges }(i,j)}(i+j)/2\right)
$$
where $n_i$ is ring occupation. It translates by exactly the translation of the word. Rephase the representatives so that a matrix element between actual translates $w,w'$ carries phase $\exp(ik\cdot(X(w')-X(w)))$ or its conjugate according to Fourier convention. This amounts to diagonal unitaries since the displacement differs from the original translation by the difference of the two representative centers. A triangle preserves $X$ or moves it by a half lattice step divided by $r$. The absolute row and column sum bound $306t$ thus gives norm continuity in this gauge. Work locally in momentum coordinates, since only the spectrum must be periodic.

A common finite upper bound for $E_r(k)$ is $27r$ from a single orbit with $r$ distinct two-particle rings. The [cutoff estimate](square_root.md#a-cutoff-error-estimate) with $\Lambda>27r$ now gives uniform convergence of the compressed bottoms. Hence $e_r=\min_k E_r(k)$ by compactness. One could use just the preceding two-grade localization estimate for uniform convergence.

## All charge splits and the possible hole channel

Write $e_0^\circ$ for the energy of a **nonempty** neutral disturbance. It is at least $\beta>0$. Any negative charge has bottom zero by removing particles from separated reference rings, leaving their rings in vacuum. Placing an extra such hole far away gives $e_j\le e_{j+1}$ for $j\ge1$. Subadditivity gives $e_{i+j}\le e_i+e_j$ for positive charges. The fixed-charge energies diverge since $e_j\ge jW$.

Taking the infimum over momentum of (1), a two-copy bottom on the plane is just the sum of the plane bottoms. This follows by a tensor product lower bound and products of near-minimizers. Therefore the global breakup energy is
$$
 B_r=\min\left\{e_r+e_0^\circ,\quad e_{r+1},\quad
                    \min_{1\le i<r}(e_i+e_{r-i})\right\}. \tag{2}
$$
An empty minimum is infinite. More fragments are included since either copy can itself split. At any specified momentum the breakup threshold is at least $B_r$. The breakup formula alone would allow $e_3=e_2$. The subsequent [strict addition proof](../strict-addition/README.md) excludes that equality and every other equality between consecutive nonnegative charges. Thus $e_2<2e_1$ suffices for isolation of the minimizing two-excess level.

## Selecting a stable charge

Take a strict record $r$ of decreasing cost per excess, so $e_i/i>e_r/r$ for all $1\le i<r$. Include $r=1$ as the first record. Take the **last** $p\ge r$ for which $e_p=e_r$. It exists by divergence. By [strict addition](../strict-addition/README.md) we now know $p=r$. Even using only the earlier non-strict monotonicity, $p$ is itself a strict record by monotonicity and the choice of $r$. For $0<i<p$,
$$
 e_i+e_{p-i} > i\,e_p/p+(p-i)e_p/p=e_p.
$$
Both other entries in (2) exceed $e_p$ as well. Consequently $e_p<B_p$. At every minimizing momentum $E_p(k)$ is an isolated eigenvalue below the entire essential spectrum. Continuity keeps the strict breakup inequality on an open neighborhood.

If $W<e_1$, for every $\mu\in(W,e_1)$ the least $r$ with $e_r/r<\mu$ is a strict record. The corresponding $p$ has $e_p/p<\mu$. Conversely a single level below $p e_1$ implies $W<e_1$ by the pressure formula. If $r$ is the first charge attaining $W$, it is a strict record and $p=r$ since $e_{r+1}\ge(r+1)W>e_r$. If the infimum is unattained, every fixed finite list has its minimum ratio strictly above $W$.

In particular $W=e_1$ forces $e_r=r e_1$ at every positive charge by subadditivity. In that case the one-excess minimum is isolated in its momentum fiber, while the global bottoms for $r\ge2$ meet global breakup. This statement does not exclude discrete levels relative to a higher threshold at other momenta.
