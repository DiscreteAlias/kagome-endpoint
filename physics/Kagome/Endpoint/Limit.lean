import Kagome.Endpoint.OpeningPair

/-!
Qualitative convergence on all compatible square periods. The only
hypotheses are positive fixed excess and anisotropy above the endpoint.
The estimate controls approach from below. The stronger two-sided rate
has a separate, explicit cell splitting hypothesis.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint
open Filter Topology LocalSpin Convergence Variational

variable {m : ℕ} {Δ : ℝ}

theorem physical_opening (hm : 0 < m) (hΔ : -(1/2) < Δ) (H : ℝ) :
    ∀ᶠ n in atTop, Outward n m Δ (badConstant Δ) (ambiguityConstant Δ 18) (bound Δ) H :=
  eventually_outward hΔ (by norm_num) hm OpeningTests.eventual_pair

def openingConstant (m : ℕ) (Δ : ℝ) : ℝ :=
  let a := badConstant Δ
  let b := ambiguityConstant Δ 18
  1 + 4 * cap m Δ * (overhead a b (bound Δ) + loss a b * cap m Δ)

theorem fixed_excess_lower (hm : 0 < m) (hΔ : -(1/2) < Δ) :
    ∀ᶠ n in atTop, ε m Δ - openingConstant m Δ / side n ≤ E n m Δ := by
  have comp := opening_bound hΔ.le (badConstant_nonneg hΔ)
    (ambiguityConstant_nonneg hΔ (by norm_num : (0:ℝ) ≤ 18)) (bound_nonneg Δ)
    (physical_opening hm hΔ (cap m Δ))
  exact comp.mono fun _ h => sub_le_iff_le_add.mpr h

/-- The periodic sector infima converge to the plane infimum.
The proof never assumes rates, realization of the numerical witnesses,
or a way to split a state into a prescribed number of cells. -/
theorem fixed_excess_limit (hm : 0 < m) (hΔ : -(1/2) < Δ) :
    Tendsto (fun n => E n m Δ) atTop (𝓝 (ε m Δ)) :=
  tendsto_of_pair hΔ (by norm_num : (0:ℝ) ≤ 18) hm OpeningTests.eventual_pair

theorem heisenberg_limit (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n => E n m 1) atTop (𝓝 (ε m 1)) := fixed_excess_limit hm (by norm_num)

theorem two_sided_of_split (hm : 0 < m) (hΔ : -(1/2) < Δ)
    (move : ∀ᶠ n in atTop, Split n m Δ) :
    ∀ᶠ n in atTop, |E n m Δ - ε m Δ| ≤
      rateConstant (loss (badConstant Δ) (ambiguityConstant Δ 18))
        (overhead (badConstant Δ) (ambiguityConstant Δ 18) (bound Δ))
        (cap m Δ) m / side n :=
  (fixed_excess_of_pair_split hΔ (by norm_num : (0:ℝ) ≤ 18) hm OpeningTests.eventual_pair move).1

end Kagome.Endpoint

