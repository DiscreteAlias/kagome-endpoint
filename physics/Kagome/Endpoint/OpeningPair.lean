import Kagome.Endpoint.OpeningGeometry
import Kagome.Endpoint.LocalSpinOpening

/-!
# Summing the tests over all translations

At any fixed test index and fixed one of the nine inspected anchors,
the translated up face runs through the torus exactly once. This keeps
the incidence error independent of the number of successive tests.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.OpeningTests
open Spin Finset LocalSpin Filter
open Variational (Sq ex ey point side side_three)
open Color (Paint Hue)
open Projection.Periodic (Site)
open Kagome.Fixed.Projection (Colour ind)
open Kagome.Fixed.Projection.Torus (Vertex)
open Localization (Wave Sample Test prob twoPass size)
open scoped Classical

variable {M : ℕ} [NeZero M]

theorem sum_costAt (φ : State (Site (Sq M))) :
    (∑ x, costAt x φ) ≤ incidence φ := by
  conv_rhs => rw [incidence,Fintype.sum_prod_type]
  apply sum_le_sum
  intro x _
  rw [Fintype.sum_bool,add_comm]
  exact le_add_of_nonneg_right (mass_nonneg _)

def panel (x : Sq M) (k : ℕ) (r : I) := point (station x k) (δ r)

theorem translated_cost (k : ℕ) (φ : State (Site (Sq M))) :
    (∑ x, ∑ r, costAt (panel x k r) φ) ≤ 9 * incidence φ := by
  rw [sum_comm]
  have step (r : I) : (∑ x, costAt (panel x k r) φ) ≤ incidence φ :=
    ((station_equiv M k (δ r)).sum_comp (fun y => costAt y φ)).trans_le (sum_costAt φ)
  apply le_trans (sum_le_sum fun r _ => step r)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  norm_num

def total (p : Paint (ex M) (ey M)) (a d : Hue) (φ : State (Site (Sq M))) (k : ℕ) :=
  ∑ x, mass (keep (before p a d (panel x) k) φ)

theorem total_zero (p : Paint (ex M) (ey M)) (a d : Hue)
    {φ : State (Site (Sq M))} (hn : mass φ = 1) : total p a d φ 0 = size M := by
  have h : keep (fun _ => True) φ = φ := by funext w; simp [keep]
  simp [total,before,h,hn,size,Sq,ZMod.card]

theorem total_step (p : Paint (ex M) (ey M)) {a d : Hue} (ne : a ≠ d)
    (φ : State (Site (Sq M))) (k : ℕ) (hk : k < M/128) :
    163 * total p a d φ (k+1) ≤ 162 * total p a d φ k + 18 * incidence φ := by
  have steps := sum_le_sum (s := univ) (fun x _ =>
    before_step p ne (panel x) φ (n := k) (fun _ hl => station_ne x hl hk))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at steps
  unfold total
  linarith only [steps,translated_cost k φ]

theorem lifted_probability (ξ : Wave M) (A : Sample M → Prop) (G : Event (Sq M))
    (h : ∀ s, A s → G (sample M s)) :
    prob ξ A ≤ mass (keep G (decode ξ)) := by
  rw [prob,mass,← (sample M).sum_comp]
  apply sum_le_sum
  intro s _
  by_cases hs : A s
  · simp [keep,h s hs,decode,ind,hs,Complex.sq_norm]
  · simpa [ind,hs] using Complex.normSq_nonneg (keep G (decode ξ) (sample M s))

theorem sum_pass (p : Paint (ex M) (ey M)) (ξ : Wave M) (c : Test)
    (hit : ∀ b s, twoPass M b c s → ∀ k < M/128,
      TestAt p (c.2.1.1.val : Hue) (c.2.1.2.val : Hue)
        (panel (start b c.1) k) (sample M s)) :
    (∑ b, prob ξ (twoPass M b c)) ≤
      total p (c.2.1.1.val : Hue) (c.2.1.2.val : Hue) (decode ξ) (M/128) := by
  rw [total,← (start_equiv M c.1).sum_comp]
  apply sum_le_sum
  intro b _
  exact lifted_probability ξ _ _ fun s hs => before_of_pass _ _ _ _ _ (hit b s hs)

/-- A finite-size bound before absorbing the tail. No excess, ground-state
or energy hypothesis is used. -/
theorem finite_pair (p : Paint (ex M) (ey M)) (ξ : Wave M)
    (hn : Localization.mass ξ = 1) (c : Test) :
    (∑ b, prob ξ (twoPass M b c)) ≤
      (162/163:ℝ)^(M/128) * size M + 18 * incidence (decode ξ) := by
  have ne : (c.2.1.1.val : Hue) ≠ c.2.1.2.val := fun h => c.2.2 (Opening.cast_colour_inj h)
  refine (sum_pass p ξ c (fun b s h _ hk => twoPass_test p b c s h hk)).trans ?_
  have step := recurrence (N := M/128) _ _ (incidence_nonneg (decode ξ)) (total_step p ne (decode ξ))
  rw [total_zero _ _ _ ((decode_mass ξ).trans hn)] at step
  exact step

/-- The two-colour input simultaneously for every normalized state and
every ordered pair of colours on either translated rectangle. -/
theorem eventual_pair : ∀ᶠ n in atTop, PairBound (side n) 18 := by
  filter_upwards [side_tends.eventually eventual_recurrence] with n tail
  intro ξ hn c
  let p := colors (side_three n)
  have ne : (c.2.1.1.val : Hue) ≠ c.2.1.2.val := fun h => c.2.2 (Opening.cast_colour_inj h)
  refine (sum_pass p ξ c (fun b s h _ hk => twoPass_test p b c s h hk)).trans ?_
  exact tail _ _ (incidence_nonneg (decode ξ)) (total_zero p _ _ ((decode_mass ξ).trans hn)).le
    (total_step p ne (decode ξ))

end Kagome.Endpoint.OpeningTests
