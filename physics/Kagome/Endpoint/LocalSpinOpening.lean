import Kagome.Endpoint.LocalSpinBudgets
import Kagome.Endpoint.OpeningWinners
import Kagome.Endpoint.Opening

/-!
# The remaining rectangular probability estimate

The bulk estimates control failures and changes of the winning colour.
The only further probability estimate used below is a two-colour test on
a single rectangle, summed over its translations. It is independent of
the anisotropy and of the sector of the input wave.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.LocalSpin
open Finset Filter Topology Localization
open Kagome.Fixed.Projection.Torus
open Kagome.Fixed.Packing (rings cellSide slotSide)
open Color (Paint defects packing)
open Color.Bulk (tau radius)
open Variational (Sq ex ey side volume cost)
open Plateau (Spins)
open Convergence (Representative Ready Outward PeriodicReturn cap)
variable {M n ℓ m : ℕ} [NeZero M] {Δ H e A : ℝ}

/-- The two-colour estimate after absorbing the uniform tail into one. -/
def PairBound (M : ℕ) [NeZero M] (A : ℝ) : Prop :=
  ∀ ξ : Wave M, mass ξ = 1 → ∀ c : Test,
    (∑ b, prob ξ (twoPass M b c)) ≤ 1 + A * incidence (decode ξ)

/-- The tested rectangles do not depend on the period of the rest of the grid. -/
theorem PairBound.apply {ξ : Wave M} (h : PairBound M A) (u : mass ξ = 1)
    (ℓ : ℕ) (c : Test) :
    (∑ b, prob ξ (twoPass ℓ b c)) ≤ 1 + A * incidence (decode ξ) := h ξ u c

theorem pairBound_of_tail (ht : size M * (18 / 19 : ℝ) ^ (M / 128) ≤ 1)
    (h : ∀ ξ : Wave M, mass ξ = 1 → ∀ c : Test,
      (∑ b, prob ξ (twoPass M b c)) ≤
        size M * (18/19 : ℝ) ^ (M/128) + A * incidence (decode ξ)) :
    PairBound M A :=
  fun ξ hn c => (h ξ hn c).trans (add_le_add ht le_rfl)

theorem exceptional_count (c : Paint (ex M) (ey M)) (s : Sample M) :
    (exceptional c s).length = (defects c (sample M s) tau).card := by
  classical
  rw [exceptional,length_toList]
  apply card_bij (fun x _ => vertex M x)
  · intro x hx
    exact (Color.mem_marked _ _).mpr (mem_filter.mp hx).2
  · exact fun _ _ _ _ e => (vertex M).injective e
  · intro y hy
    obtain ⟨x,rfl⟩ := (vertex M).surjective y
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(Color.mem_marked _ _).mp hy⟩,rfl⟩

theorem exceptional_mass (c : Paint (ex M) (ey M)) (ξ : Wave M) :
    (∑ s, ‖ξ s‖ ^ 2 * ((exceptional c s).length : ℝ)) =
      ∑ w, Complex.normSq (decode ξ w) * ((defects c w tau).card : ℝ) := by
  rw [← (sample M).sum_comp]
  simp only [decode, Equiv.symm_apply_apply, exceptional_count, Complex.sq_norm]

def badConstant (Δ : ℝ) : ℝ := budget / gap Δ
def ambiguityConstant (Δ A : ℝ) : ℝ := 12 * (budget + A) / gap Δ

theorem badConstant_nonneg (hΔ : -(1/2) < Δ) : 0 ≤ badConstant Δ :=
  div_nonneg budget_pos.le (gap_pos hΔ).le

theorem ambiguityConstant_nonneg (hΔ : -(1/2) < Δ) (hA : 0 ≤ A) :
    0 ≤ ambiguityConstant Δ A :=
  div_nonneg (mul_nonneg (by norm_num) (add_nonneg budget_pos.le hA)) (gap_pos hΔ).le

theorem incidence_scale (ξ : Wave M) (hΔ : -(1/2) < Δ) {r : ℝ} (hr : 0 ≤ r) :
    r * incidence (decode ξ) ≤ r / gap Δ * energy (xxz M hΔ.le) ξ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (gap_pos hΔ), mul_assoc, mul_comm _ (gap Δ)]
  exact mul_le_mul_of_nonneg_left (incidence_le_energy hΔ.le ξ) hr

/-- The two budgets, witnesses and normalized input for every dividing grid. -/
def inputs (hΔ : -(1/2) < Δ) (hA : 0 ≤ A) (pair : PairBound M A)
    (c : Paint (ex M) (ey M)) (large : 100*radius ≤ M) (hm : 0 < m)
    (ξ : Wave M) (unit : mass ξ = 1) (hk : Sector (packing (Sq M) + m) ξ)
    (period : ℓ ∣ M) :
    Inputs (xxz M hΔ.le) ξ ℓ (badConstant Δ) (ambiguityConstant Δ A) := by
  obtain ⟨pos,bad⟩ := physical_budgets c large hm (decode ξ)
    ((decode_mass ξ).trans unit) (decode_sector ξ hk)
  refine {
    large := le_trans (by decide : 8 ≤ 100*radius) large
    period := period
    normalized := unit
    bad := exceptional c
    winners := fun s _ => winners c s
    badBudget := ?_
    ambiguity := ?_
  }
  · rw [exceptional_mass]
    exact bad.trans (incidence_scale ξ hΔ budget_pos.le)
  · apply le_trans (ambiguity_pairs ξ ℓ _ (pair.apply unit ℓ))
    apply le_trans _ (incidence_scale ξ hΔ
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) (add_nonneg budget_pos.le hA)))
    linarith only [pos]

/-- The representative comes from the state realizing the periodic energy.
All projected energies are the physical energies in the same spin basis. -/
theorem representative (hΔ : -(1/2) < Δ) (hA : 0 ≤ A) (pair : PairBound (side n) A)
    (large : 100*radius ≤ side n) (hm : 0 < m) (period : ℓ ∣ side n)
    (he : e ∈ periodic n m Δ) :
    ∃ r : Representative (side n) ℓ m (badConstant Δ) (ambiguityConstant Δ A) (bound Δ) e,
      ∀ ξ, energy r.K ξ = cost (ex (side n)) (ey (side n)) Δ (1+2*Δ) (decode ξ) := by
  obtain ⟨_,p,_,unit,hk,hcost⟩ := he
  have hs := encode_sector p hk
  have hi := inputs hΔ hA pair (colors (Variational.side_three n)) large hm (encode p)
    ((encode_mass p).trans unit) (by rw [packing_eq]; exact hs) period
  refine ⟨{
    K := xxz (side n) hΔ.le
    ψ := encode p
    inputs := hi
    sector := by rw [Convergence.ring_count]; exact hs
    cost := (energy_encode hΔ.le p).trans hcost
    uniform := le_rfl
  }, energy_eq hΔ.le⟩

/-- The plane patch keeps the exact cost of every selected branch. -/
theorem outward (hΔ : -(1/2) < Δ) (hA : 0 ≤ A) (pair : PairBound (side n) A)
    (large : 100*radius ≤ side n) (hm : 0 < m) :
    Outward n m Δ (badConstant Δ) (ambiguityConstant Δ A) (bound Δ) H := by
  intro e he _
  obtain ⟨r,eq⟩ := representative hΔ hA pair large hm (dvd_refl _) he
  exact ⟨r,Opening.transport Δ r eq⟩

theorem eventually_outward (hΔ : -(1/2) < Δ) (hA : 0 ≤ A) (hm : 0 < m)
    (pair : ∀ᶠ n in atTop, PairBound (side n) A) :
    ∀ᶠ n in atTop, Outward n m Δ (badConstant Δ) (ambiguityConstant Δ A) (bound Δ) H := by
  filter_upwards [pair, side_tends.eventually (eventually_ge_atTop (100*radius))] with n p h
  exact outward hΔ hA p h hm

/-- Convergence requires only the summed rectangular probability estimate. -/
theorem tendsto_of_pair (hΔ : -(1/2) < Δ) (hA : 0 ≤ A) (hm : 0 < m)
    (pair : ∀ᶠ n in atTop, PairBound (side n) A) :
    Tendsto (fun n => E n m Δ) atTop (𝓝 (ε m Δ)) :=
  Convergence.tendsto_of_opening hΔ.le (badConstant_nonneg hΔ)
    (ambiguityConstant_nonneg hΔ hA) (bound_nonneg Δ) (eventually_outward hΔ hA hm pair)

/-- For the return direction it suffices to split an arbitrary normalized
physical branch with the indicated empty bridges into packable cells. -/
def Split (n m : ℕ) (Δ : ℝ) : Prop :=
  let t := cellSide (side n) (slotSide m)
  ∀ᶠ i in atTop, t ∣ side i →
    ∀ (b : Vertex (side i)) (a : Kagome.Fixed.Projection.Colour) (ξ : Wave (side i)),
      Ready t m b a ξ →
        Inward (side n) m (periodic n m Δ)
          (cost (ex (side i)) (ey (side i)) Δ (1+2*Δ) (decode ξ))

theorem periodic_return (hΔ : -(1/2) < Δ) (hA : 0 ≤ A) (hm : 0 < m)
    (pair : ∀ᶠ i in atTop, PairBound (side i) A) (move : Split n m Δ) :
    PeriodicReturn n m Δ (badConstant Δ) (ambiguityConstant Δ A) (bound Δ) H := by
  unfold Split at move
  unfold PeriodicReturn
  dsimp only at move ⊢
  filter_upwards [pair,side_tends.eventually (eventually_ge_atTop (100*radius)),move]
    with i tests large transfer
  intro period e he _
  obtain ⟨r,eq⟩ := representative hΔ hA tests large hm period he
  refine ⟨r,?_⟩
  intro b a ready
  rw [eq]
  exact transfer period b a _ ready

theorem fixed_excess_of_pair_split (hΔ : -(1/2) < Δ) (hA : 0 ≤ A) (hm : 0 < m)
    (pair : ∀ᶠ i in atTop, PairBound (side i) A) (move : ∀ᶠ n in atTop, Split n m Δ) :
    (∀ᶠ n in atTop, |E n m Δ - ε m Δ| ≤
      rateConstant (Convergence.loss (badConstant Δ) (ambiguityConstant Δ A))
        (Convergence.overhead (badConstant Δ) (ambiguityConstant Δ A) (bound Δ))
        (cap m Δ) m / side n) ∧
    Tendsto (fun n => E n m Δ) atTop (𝓝 (ε m Δ)) := by
  apply Convergence.fixed_excess_periodic hm hΔ.le (badConstant_nonneg hΔ)
    (ambiguityConstant_nonneg hΔ hA) (bound_nonneg Δ) (eventually_outward hΔ hA hm pair)
  exact move.mono fun _ t => periodic_return hΔ hA hm pair t

end Kagome.Endpoint.LocalSpin
