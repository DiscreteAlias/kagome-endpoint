# Two excess flips with a common cutoff on marked centers

**With two or three total marks, contact lowers the energy below the separated spectrum at every momentum.** The comparison includes arbitrary relative distances, all allowed allocations of the marks and all ways of splitting the excess. The result concerns these two compressions of the Heisenberg Hamiltonian. Binding after removing the cutoff remains open.

| Total marks allowed | Bottom of the separated spectrum | First interacting energy | Levels below separation at every momentum |
|---|---|---|---|
| 2 | $3-\sqrt{5}$ | $(0.73047185,0.73047186)$ | Exactly three, at the same energy |
| 3 | $(0.55214948525476,0.55214948525477)$ | $<0.541753$ | At least three, with the third below 0.542169 |

At three marks the first energy is below **0.5406191** throughout $|k_x|\le 0.002$, $|k_y|\le 0.008$ radians. This includes the off-axis phases used in the [previous packet test](../expanded-packet/README.md#why-the-previous-threshold-fails-by-nine-marks). The gap to separation there exceeds **0.01153038525**. At zero momentum the first energy is below 0.5406132. These bounds leave the minimizing momentum open.

## What the cutoff does

An occupied bridge marks both endpoints. With two marks, two distant disturbed rings cannot open another bridge. Adjacent rings can use their common bridge without increasing the mark count. The [short explicit trial](two.md#a-small-explicit-witness) shows the lowering by hand. Allowing one more mark lets either distant excitation use a neighboring ring. The separated threshold drops substantially, and a strict gap still survives.

The total excess stays **two** in every comparison. At three marks the separated trial can use allocations $(1,1),(2,1),(1,2)$ and their coherent superpositions. The numbers in these allocations count marked centers. Doubling the best one-excess energy at the three-mark cutoff would give the two copies up to six marks. That would change the question.

## Proof and replay

1. [Separation at a general finite cutoff](separation.md) identifies the bottom of the essential spectrum via channels with a common mark budget. It also explains the limit of the global comparison to the one-plus-one channel.
2. [Two marks](two.md) gives the separated threshold, a compact trial, and the full multiplicity argument by reflection and integer bounds.
3. [Three-mark separation](continuum.md) treats every distant configuration. Reflection at a bridge reduces the threshold calculation to nine central coordinates.
4. [Contact energies](contact.md) constructs three trial directions in each momentum fiber and checks their interference. A second trial covers the off-axis rectangle. A variational upper bound suffices here because the separated estimates are lower bounds at the very same cutoff.

From the repository root, run

```sh
bash research/matched-cutoffs/run.sh
```

Use 64-bit Linux, Bash, GNU C++17 with signed 128-bit integers, Python 3 with assertions enabled, NumPy and SciPy. The script builds in a temporary directory and requires no network. It constructs the matrices and trial vectors from scratch. Floating point proposes factors and solves for the continuum calculation. Integer inequalities determine acceptance. See the [sample output](replay.log).

The model and conventions are those of the [expanded packet](../expanded-packet/README.md). This computer-assisted work used AI assistance and is outside the v0.2.0 Lean proofs. It does not rely on the higher-cutoff comparison estimates.
