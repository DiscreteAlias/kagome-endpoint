# Fixed-excess convergence review

**Verdict.** I found no counterexample to the stated two-sided estimate for fixed positive integer excess and fixed real anisotropy strictly above −1/2. This assessment uses the release sources, saved declarations in `records/v3/full-physics.log` lines 97–169 and independent finite checks. I did not recompile the Mathlib extension or independently verify the upstream bulk theorem. The saved axiom report for the rate lists only `propext`, `Classical.choice` and `Quot.sound`.

## What survived attempted refutation

- **Definitions and nonemptiness.** `Physical.lean` uses normalized, exact-count periodic witnesses. The variable support permits the whole torus. The plane infimum is over guarded finite waves, with the cost of every touched triangle. `Convergence.trialCost_eq` gives a plane witness of cost m(2+Δ), and `Patch.eventually_periodic` embeds it for all sufficiently large sides. This matters because at L=9, m=217 would demand 244 down spins on 243 sites. A real infimum of an empty set cannot represent the physical energy there. The eventual statement avoids this problem.
- **Order of limits.** `Convergence.return_of_periodic` chooses an auxiliary system after fixing the target width ℓ and the finite trial. For ℓ positive, i=ℓ(N+3)−3 is at least N and ℓ divides 3(i+3). This closes a potential vacuity in `Split`. It imposes no divisibility or uniform diameter restriction on the target sequence. `Sweep.select` uses positive total weight, guaranteed for the bounded trials by ℓ≥2AH. The additional 1 in the numerator pays for the near-infimum error in `BoundedTrials.near`.
- **Entanglement and seams.** `CellEnergy.average` and `split_pair` condition both slices on one common configuration. `Opening.face_inj_of_centres` and `faithful_face` require injectivity on the guarded faces and forbid a frozen copy from aliasing an occupied site. Multiple exterior copies can coincide. `CellReturn.selected` uses slots indexed by list positions. `Packing.repack` keeps deficits signed, stops after the first positive-prefix crossing, and pays any overshoot by emptying unused rings in `Stitch.selected`. The comments calling the cell costs “minima” in `Rate.lean` are stronger than the actual premises. Attainable costs suffice.

## Quantitative limitations

At m=Δ=1, `LocalSpin.budget` is at least 2^97 by `Cover.gamma_ge`. Then A=60·budget+432, H=4 and t=3. Substitution in `convergenceConstant` gives C=1+48(54+274A)≥1.2504×10^35. The sufficient normalization premise in `Cuts.bound` alone forces L≥24A≥2.2817×10^32. This is an asymptotic result. The finite packet bounds rely on different arguments.

The active `OpeningTests.total_step` uses 162/163, not the 18/19 in the separate auxiliary `Localization.eventual_tail`. The direct tail M²(162/163)^⌊M/128⌋ exceeds one at M=549,885 and is ≤1 for all M≥549,888. Within each quotient block its maximum occurs at the last integer. Successive block maxima have decreasing ratio, already below one at block 4,296. This threshold applies only to the explicit tail. At Δ=−1/2 the fully occupied triangle has zero cost and incidence mass 3, precluding the positive incidence constant used here. The result does not infer convergence uniform in m or Δ, a gap above all states, or equality between the bulk width and ε(1,Δ).

## Reproduction

Run `python3 -B tools/check_convergence.py` from the repository root. This independent model test does not constitute a Lean replay.

| Test | Result |
| --- | --- |
| Periodic cells of widths 3, 6, 9, 12, 15, three alignments, seam translations and strips | 225 arrays passed. 335 exterior aliases occurred in the single-period charts. Removing the guard caused a face collision. |
| Complex entangled wave on side 48, width 12, 769 particles, with all 20 occupations of three particles on six active sites | Unique passing colour. Exact weighted mean of the conditional costs equaled (227182+373Δ)/295. Independent samples broke particle count. A separate adjacent pair broke energy additivity when separation was dropped. |
| All positive-excess lists of four cell counts in 0…27 plus two boundary cases | 612,838 passed, including maximal overshoot 23 and nine identical selected counts. |
