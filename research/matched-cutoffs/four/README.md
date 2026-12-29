# Two excess flips and four total marks

**At the tested off-axis momentum, the interacting energy is below 0.416611 and the separated threshold is at least 0.428.** The strict gap exceeds 0.011389. Both calculations allow at most four marked centers in total at the Heisenberg point. These are computer-assisted bounds outside Lean. They leave open the sign of the interaction after removing the cutoff.

Use the common translation momentum $k$ on the coarse triangular lattice. Set $q=k_x^2+k_y^2-k_x k_y$ in radians and let $E_4(k)$ and $C_4(k)$ denote the interacting bottom and bottom of the essential spectrum. The results are

$$
 \begin{aligned}
 E_4(k)&<0.416608+0.051508q,\\
 0.428&\le C_4(k)<0.4406+0.11q.
 \end{aligned}
$$

In particular $E_4(k)<C_4(k)$ throughout **$q\le0.221$**. There is at least one discrete level below the essential spectrum there. At zero momentum the gap exceeds 0.011392. At $k=(2\arctan(1/1024),2\arctan(1/256))$ we have $q<0.000051$ and $C_4(k)<0.440606$. The estimates do not locate the minimizing momentum.

## Why the comparison works

The [general separation argument](../separation.md) accounts for arbitrary distances, all charge splits and more than two fragments. It reduces the lower bound to two separated regions with a **joint** mark restriction. This constraint allows the two regions to exchange the use of a mark through coherent superpositions.

1. [Other charge splits](fragment.md) cost at least 0.500575. This includes neutral disturbances and regions with fewer particles than in the crystal.
2. For two one-excess regions, [condition on the spectator](two_price.md). A one-mark spectator has two orthogonal sectors. Which sector it occupies changes the lower bound needed on the active region. This keeps the allowed entanglement in the joint space.
3. [The direct star inequality](direct.md) provides a uniform floor on every individual triple. The [Schur complement calculation](contact_star.md) then bounds the full return from each triple to its possible parents simultaneously. The four cases are a triangle, a bent path, a line, and an edge with an isolated site. Three isolated sites have no return to a pair.
4. The [separated trial](sepupper.md) supplies the upper bound. Throughout $q\le0.221$ it lies below 0.500575. Consequently the minimizing channel is one excess in each region.
5. The [interacting trial](contact4.md) includes every connected four-center support and all their nonempty subsets. The bound uses exact integer contractions and an average over twelve trial orientations at fixed momentum.

## Adding the two operator bounds

Let $V$ be the three-dimensional ring subspace of cyclic separation sums at a singleton, $U$ its complement, and $P_j$ the sector with $j$ marks. Each entry is a certified contribution in millionths from the active region. Each row is a simultaneous operator lower bound on the allowed active space.

| Spectator | Active $V$ | Active $U$ | Active $P_2$ | Active $P_3$ |
|---|---:|---:|---:|---:|
| $V$ | 214000 | 170000 | 156500 | 47000 |
| $U$ | 258000 | 214000 | 126500 | −790000 |
| $P_2$ | 271559 | 301558 | 215000 | excluded |
| $P_3$ | 381966 | 1219000 | excluded | excluded |

Add this array and its transpose. The smallest allowed entry is 428000. The resulting bound applies to all superpositions since each row was conditioned only on the spectator. In particular the negative contribution against $P_3$ is more than covered by the complementary singleton floor. No fixed choice of the two individual mark counts is needed.

## Replay

From the repository root, use 64-bit Linux with Bash, GNU C++17, Python 3.10 or later, NumPy and SciPy. Keep assertions enabled.

```sh
bash research/matched-cutoffs/four/run.sh
```

The script builds in a temporary directory. It reads the three short lists of integer prices, reconstructs the local operators, checks the separated lower bounds and both trials, then removes the build products. The [sample output](replay.log) includes the proposed solve residuals. The exact inequalities determine acceptance. Residual sizes can vary with the floating-point solver.

The common cutoff itself can favor contact. See [removing the cutoff](../separation.md#removing-the-cutoff) for a criterion involving the global one-plus-one gap as the budget increases.
