import Kagome.Endpoint.LocalSpin
import Kagome.Quantum.Bulk
import Kagome.Plateau.Boxes

/-!
Control of the exceptional set and of strictly positive excess from the
periodic bulk theorem. Its reference energy is the isotropic spin weight.
The extremal triangle estimate compares that weight to the incidence
squares, so these estimates also apply to negative anisotropy.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.LocalSpin
open Finset Guide Color Color.Bulk
open Variational (Sq ex ey side volume)
open Plateau (Spins Cells first second form)
open Projection.Periodic (torus SystoleAtLeast)
variable {M n m : ℕ} [NeZero M] {Δ : ℝ}

theorem faceWeight_le {E : Type} [DecidableEq E] [Fintype E] {i j k : E}
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (p : Spin.State E) :
    Spin.faceWeight i j k p ≤ 3/2 * Spin.mass (Spin.Q i j k p) := by
  have ht := Variational.triangle_pos i j k ij jk ki (le_refl (-(1/2 : ℝ))) p
  rw [form_eq,Variational.pairs,Plateau.form_add,Plateau.form_add,
    pair_form,pair_form,pair_form,raise_mass,raise_mass,raise_mass] at ht
  simp only [Spin.faceWeight,Module.End.mul_apply]
  linarith

theorem weight_le_incidence (p : Spin.State (Spins (Sq M))) :
    Spin.weight (torus (ex M) (ey M)) p ≤ 3/2 * incidence p := by
  rw [Spin.weight,incidence,mul_sum]
  apply sum_le_sum
  intro f _
  obtain ⟨a,b,c⟩ := Plateau.all_different (ex M) (ey M) f
  exact faceWeight_le a b c p

def colors (d : 3 ∣ M) : Paint (ex M) (ey M) :=
  ⟨Variational.hue d, Variational.hue_ex d, Variational.hue_ey d⟩

theorem packing_eq (n : ℕ) : packing (Sq (side n)) = volume n / 9 := by
  have h : volume n = 9 * packing (Sq (side n)) := Color.spins (colors (Variational.side_three n))
  rw [h]
  omega

theorem generated (M : ℕ) [NeZero M] : Generated (ex M) (ey M) :=
  Plateau.generated_box M M

omit [NeZero M] in
theorem systole {L : ℕ} (big : L ≤ M) : SystoleAtLeast (ex M) (ey M) L :=
  Plateau.periods_box big big

/-- A common constant for the two estimates. It need not be small. -/
def budget : ℝ := 2^97 * Cover.gamma

theorem budget_pos : 0 < budget := by
  have h := Cover.gamma_ge
  unfold budget
  positivity

private theorem close_two {q : ℕ} {E : ℝ} (hm : 0 < m)
    (a : Estimates Cover.gamma q (q+m) E) :
    1 ≤ 2^96 * Cover.gamma * E ∧ a.f + a.z ≤ 2^96 * Cover.gamma * E := by
  have h := Guide.close Cover.gamma_ge a
  rw [Nat.cast_add] at h
  have mp : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have scale : E ≤ Cover.gamma * E := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right Cover.gamma_ge a.hE
  constructor
  · linarith only [mp,h,a.hf]
  · linarith only [mp,h,scale,a.ambiguity,a.hE,a.hz]

theorem defect_count_le (c : Paint (ex M) (ey M)) (w : Finset (Spins (Sq M))) :
    ((defects c w tau).card : ℝ) ≤ (∑ x, F c w x) + ∑ x, Z c w x := by
  have hf : (∑ x, F c w x) = ((failures c w tau).card : ℝ) := by simp [F,flag]
  rw [hf,Z_count,defect_count,Nat.cast_add]
  exact add_le_add le_rfl (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- Both controls use the same incidence sum, with no constants depending
on the physical size, the excess or the anisotropy. -/
theorem physical_budgets (c : Paint (ex M) (ey M))
    (large : 100*radius ≤ M) (hm : 0 < m) (p : Spin.State (Spins (Sq M)))
    (unit : Spin.mass p = 1) (hk : Spin.Sector (packing (Sq M) + m) p) :
    1 ≤ budget * incidence p ∧
    (∑ w, Complex.normSq (p w) * ((defects c w tau).card : ℝ)) ≤ budget * incidence p := by
  let a := Cover.estimates c p (systole large) hk unit (Quantum.physical_Q c p (generated M))
  have step : 2^96 * Cover.gamma * Spin.weight (torus (ex M) (ey M)) p ≤
      budget * incidence p := by
    have hg : 0 ≤ Cover.gamma := zero_le_one.trans Cover.gamma_ge
    have h := mul_le_mul_of_nonneg_left (weight_le_incidence p) hg
    have z := mul_nonneg hg (incidence_nonneg p)
    unfold budget
    linarith only [h,z]
  obtain ⟨h₁,h₂⟩ := close_two hm a
  refine ⟨h₁.trans step, le_trans ?_ (h₂.trans step)⟩
  change _ ≤ meanCount (fun w => Complex.normSq (p w)) (F c) +
    meanCount (fun w => Complex.normSq (p w)) (Z c)
  rw [meanCount,meanCount,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (defect_count_le c w) (Complex.normSq_nonneg _)

end Kagome.Endpoint.LocalSpin
