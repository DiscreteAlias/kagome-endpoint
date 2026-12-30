# Which endpoint corrections are necessary at larger shifts?

The [signed correction](README.md#a-correction-that-cancels) mixes end parities only within the side-odd three-particle sector of the reduced patch. A second parity is **necessary** at larger shifts. This is a local obstruction to a proof strategy. It gives no instability on an extended wall.

Restore the [full 26-spin patch](../full-walls/README.md#an-obstruction-for-a-longer-open-strip-at-01265) $A_\mu$ with the four deeper allowances and physical hopping at chemical shift $\mu$. Use $R_e$ for end reversal, now also reversing the deeper endpoints. Let $Q$ be any self-adjoint patch operator. Consider adjacent patches sharing three spins and require
$$
 (A_\mu+Q)_t+(A_\mu-Q)_{t+1}\succeq 2\delta I,\qquad \delta\ge0 .
$$
Write $Q_o=(Q-R_e Q R_e^*)/2$. If $v$ is any normalized vector with end zero (spins 16, 22 and 24) empty, take its product with the reversed copy $R_e v$ on the next patch. This is well-defined because the shared spins are in vacuum. End symmetry of $A_\mu$ gives
$$
 \langle v,Q_o v\rangle\ge\delta-\langle v,A_\mu v\rangle. \tag{1}
$$

The [integer tests](limits.py) construct two normalized trial directions $v_-,v_+$ in the clamped three-particle sector. These have parity $-1,+1$ respectively for the reflection exchanging the **sides** of the wall. This symmetry preserves the clamped space and commutes with its energy, so both the inner product and the mixed energy vanish. We obtain

| Direction | Strictly negative for | Upper bound on energy at $\mu=0.1265$ |
|---|---|---:|
| $v_-$ | $\mu\ge0.090$ | $-0.0178$ |
| $v_+$ | $\mu\ge0.113$ | $-0.0046$ |

Indeed, with $m=n_{17}+n_{23}+n_{25}$ the outer occupation, the operator subtracted per unit shift is $2/3-m/2$ at this count. Each trial has positive expectation of this operator. The checks evaluate both shifts exactly. As in the [earlier clamped trial](../parallel-walls/ends.py), each internal face contributes diagonal $n^2/2$ and exchanges $1/2$ before charging. The matrix at denominator 12000 has absolute row sums checked below two million. After projecting the rounded vectors onto the indicated parities, integer entries are at most two million in magnitude. The matrix products therefore fit signed 64 bits and final dot products use Python integers.

For $\mu\ge0.113$, apply (1) to all superpositions in the resulting two-dimensional trial space. The compression of $Q_o$ there is positive definite. At $0.1265$ it strictly dominates $\delta I+\operatorname{diag}(0.0178,0.0046)$ in the displayed basis. The full count-three compression of $Q_o$ thus has at least two positive eigenvalues. It changes sign under end reversal, which preserves count, so it has at least two negative eigenvalues as well. Its rank is at least four.

In particular a correction supported only on the side-odd three-particle sector of the reduced patch, extended by the identity on the four deeper spins, gives zero on $v_+$. In a total count-three trial its active count-three component requires those deeper spins to be empty, so that component still has even side parity. End reversal commutes with the side reflection. This rules out **every** such correction at $\mu\ge0.113$, even if its weights are changed and even before asking for positive margin. The same obstruction applies to a proof after the deeper-spin lower reduction, since positivity of that reduced pair with this correction would imply positivity of the unreduced pair.

Run `OPENBLAS_NUM_THREADS=1 python3 -B research/wall-corrections/limits.py` from the repository root with NumPy, SciPy and assertions enabled. [Reference output](limits.log). This proof is outside Lean.
