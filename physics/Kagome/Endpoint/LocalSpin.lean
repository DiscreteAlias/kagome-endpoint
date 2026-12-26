import Kagome.Endpoint.LocalSpinGram

/-!
The physical XXZ triangles give a localization operator for all compatible
sides. Its sum agrees with the full periodic cost on every occupation wave,
including each normalized projected branch. The same construction supplies
the incidence estimate used in the exceptional-set and ambiguity budgets.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.LocalSpin
open Finset Localization
open Kagome.Fixed.Projection.Torus
open Variational (Sq ex ey localXXZ cost side)
open Plateau (Spins Cells first second form)
variable {M n ℓ m : ℕ} [NeZero M] {Δ B X H e : ℝ}

/-- Sum of incidence squares in the periodic spin convention. -/
def incidence (p : Spin.State (Spins (Sq M))) : ℝ :=
  ∑ f : Cells (Sq M), Spin.mass (Spin.Q (first (ey M) f) (second (ex M) f) (Plateau.third f) p)

theorem incidence_nonneg (p : Spin.State (Spins (Sq M))) : 0 ≤ incidence p :=
  sum_nonneg fun _ _ => Spin.mass_nonneg _

theorem incidence_le_cost (Δ : ℝ) (p : Spin.State (Spins (Sq M))) :
    gap Δ * incidence p ≤ cost (ex M) (ey M) Δ (1+2*Δ) p := by
  rw [incidence,mul_sum,cost,Variational.saturation,Plateau.form_sum]
  apply sum_le_sum
  intro f _
  obtain ⟨a,b,c⟩ := Plateau.all_different (ex M) (ey M) f
  exact incidence_le_form _ _ _ a b c Δ p

private def op (Δ : ℝ) (v : Face M) : Wave M →ₗ[ℂ] Wave M :=
  let f := face M v
  let A := factor (first (ey M) f) (second (ex M) f) (Plateau.third f) Δ
  { toFun ξ := encode (A (decode ξ))
    map_add' ξ η := by
      rw [show decode (ξ + η) = decode ξ + decode η from rfl, map_add]
      rfl
    map_smul' c ξ := by
      rw [show decode (c • ξ) = c • decode ξ from rfl, map_smul]
      rfl }

private theorem op_mass (hΔ : -(1/2) ≤ Δ) (v : Face M) (ξ : Wave M) :
    mass (op Δ v ξ) =
      form (localXXZ Δ (first (ey M) (face M v)) (second (ex M) (face M v))
        (Plateau.third (face M v))) (decode ξ) := by
  obtain ⟨a,b,c⟩ := Plateau.all_different (ex M) (ey M) (face M v)
  change mass (encode _) = _
  rw [encode_mass,factor_mass _ _ _ a b c hΔ]

/-- Exact local representative in the original occupation-wave space. -/
def xxz (M : ℕ) [NeZero M] {Δ : ℝ} (hΔ : -(1/2) ≤ Δ) : Local M where
  op := op Δ
  C := bound Δ
  C_nonneg := bound_nonneg Δ
  bounded := by
    intro v ξ
    rw [op_mass hΔ, ← decode_mass ξ]
    exact form_le _ _ _ _ _
  locality := by
    intro v s ξ η h
    let f := face M v
    apply factor_local (first (ey M) f) (second (ex M) f) (Plateau.third f)
      Δ (decode ξ) (decode η) (sample M s)
    intro t ht
    apply h ((sample M).symm t)
    intro e he
    change ¬ boundary v e at he
    rw [boundary_iff, not_or, not_or] at he
    have hh := ht (site M e) he.1 he.2.1 he.2.2
    apply Bool.eq_iff_iff.mpr
    rw [← site_mem s e, ← site_mem ((sample M).symm t) e, Equiv.apply_symm_apply]
    exact hh

theorem q_eq (hΔ : -(1/2) ≤ Δ) (v : Face M) (ξ : Wave M) :
    q (xxz M hΔ) v ξ =
      form (localXXZ Δ (first (ey M) (face M v)) (second (ex M) (face M v))
        (Plateau.third (face M v))) (decode ξ) :=
  op_mass hΔ v ξ

theorem energy_eq (hΔ : -(1/2) ≤ Δ) (ξ : Wave M) :
    energy (xxz M hΔ) ξ = cost (ex M) (ey M) Δ (1+2*Δ) (decode ξ) := by
  rw [energy,cost,Variational.saturation,Plateau.form_sum]
  simp only [q_eq]
  exact (face M).sum_comp (fun f =>
    form (localXXZ Δ (first (ey M) f) (second (ex M) f) (Plateau.third f)) (decode ξ))

theorem energy_encode (hΔ : -(1/2) ≤ Δ) (p : Spin.State (Spins (Sq M))) :
    energy (xxz M hΔ) (encode p) = cost (ex M) (ey M) Δ (1+2*Δ) p := by
  rw [energy_eq,decode_encode]

theorem incidence_le_energy (hΔ : -(1/2) ≤ Δ) (ξ : Wave M) :
    gap Δ * incidence (decode ξ) ≤ energy (xxz M hΔ) ξ := by
  rw [energy_eq]
  exact incidence_le_cost Δ _

end Kagome.Endpoint.LocalSpin
