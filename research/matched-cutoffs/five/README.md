# A five-mark contact trial loses to separation

The new calculation determines the **lowest breakup channel** near zero and at the tested off-axis momentum. It does not determine whether the interacting bottom lies strictly below that channel. In fact the specific five-mark contact trial fails even before removing the cutoff.

Use the spin-1/2 Heisenberg model and $q=k_x^2+k_y^2-k_xk_y$. Let $E_t$ be the interacting two-excess bottom, $C_t$ the bottom of its essential spectrum, and $F_t$ the quotient of the [selected trial](contact56.md) in the most favorable of the twelve orientations tested at that momentum. Use one total budget of $t$ marked centers in all three quantities. Then

$$
 0.286752\le C_5(k)<0.34133+0.03082q .
$$

The separated minimum is attained in the **one-plus-one channel** for $q\le3.85$, in the sense of an infimum in that channel. The neutral-plus-two channel costs at least 0.460299 and every other inequivalent split costs at least 0.548428. See the [integer checks and proof of the exterior bounds](exterior.md).

| Test | Zero momentum | $q\le0.000051$ including the off-axis point |
| --- | ---: | ---: |
| Separated threshold $C_5$ | $<0.34133$ | $<0.341332$ |
| Selected five-mark quotient $F_5$ | $(0.359840,0.359841)$ | $(0.355250,0.359843)$ |
| Selected six-mark quotient $F_6$ | $<0.341647$ | $<0.341650$ |

The two-sided bounds in the second row apply to the **trial**. The full interacting problem always permits separation, so $E_5(k)\le C_5(k)$, and the same holds at six marks. A lower bound on $F_5$ says nothing about whether $E_5=C_5$. At six marks the five-mark separated trial remains allowed. Thus its upper bound is already stronger near zero than the six-mark contact upper bound. Comparing six-mark contact to the four-mark threshold of 0.428 would produce a misleading apparent gain.

## Checking the failure away from zero

At zero momentum the [integer norm and doubled numerator](contact56.log) for five marks give $F_5(0)>0.359840$. For the trial with support-centroid phases, a triangle changing the support connects two blocks differing by one neighbor. Fix the triangle and the marks other than that neighbor. The actor stays marked. Write $x,y$ for the components with that neighbor absent and present. The local matrix $T$ is real and positive. The unphased components are real. Thus the magnitude of the cross contribution is bounded by
$$
 2|\langle x,Ty\rangle|\le \langle x,Tx\rangle+\langle y,Ty\rangle .
$$
This argument can be applied on large real translation windows before introducing the phases and passing to the fiber. For that triangle distinct choices of the other marks are uncoupled.

Let $d$ be the centroid difference and use $|d|^2=d_x^2+d_xd_y+d_y^2$. The larger support has $m$ points. Its diameter divided by $m$ bounds $|d|$. For $m=2$ the sites are adjacent. For $m=3,4$ both supports come from subsets of connected four-site shapes, so the diameter is at most three. For $m=5$ the new support grows by one neighbor from a connected quadruple, so it has diameter at most four. In every case $|d|\le1$ and $1-\cos(k\cdot d)\le 2q/3$.

The sum of the diagonal energies on the right over all triangles and blocks is at most $27\cdot5$ times the trial mass. Each triangle is bounded by $9/2$ times its actor mark projector and each actor has six triangles. Hence every tested orientation satisfies
$$
 F_5(k)>0.359840-90q .
$$
In particular $F_5(k)>C_5(k)$ throughout $q\le0.0002$. This rules out these amplitudes with these phases, including their rotated and reflected versions. A new contact search must improve the trial space or coefficients. The [unrestricted criterion](../../critical-field/breakup.md) requires comparison after both contact and separation have been allowed to dress without a cutoff.

## Replay

From the repository root, run

```sh
bash research/matched-cutoffs/five/verify_exterior.sh
bash research/matched-cutoffs/five/run-contact56.sh
```

See [contact](contact56.md) and [separation](exterior.md) for dependencies. The estimates are outside Lean. The two trial spaces were constructed independently. The arithmetic in [compare.py](compare.py) checks the table and the comparison region against the replay records.
