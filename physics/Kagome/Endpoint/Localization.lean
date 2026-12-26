import Kagome.Endpoint.Rate
import Kagome.Fixed.Translation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Localization of a fixed-excess trial state

Wave functions are complex amplitudes on occupation configurations. A local
energy is given as the squared norm of a linear map, for example the positive
square root of a face Hamiltonian. We require locality and the upper quadratic
form bound of that map. Exterior projections commute with it by locality.

All expectations below are real sums. The two probabilistic inputs are a bound
on the mean number of exceptional vertices and an ambiguity bound summed over
all translations. There is no independence hypothesis.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
namespace Kagome.Endpoint.Localization
open Kagome.Fixed.Projection
open Kagome.Fixed.Projection.Torus

instance : Fintype Direction where
  elems := {.east, .south, .northwest}
  complete a := by cases a <;> simp

abbrev Sample (M : ℕ) := Config (Edge M)
abbrev Wave (M : ℕ) := Sample M → ℂ

variable {M ℓ : ℕ}

def mass (ψ : Wave M) : ℝ := ∑ s, ‖ψ s‖ ^ 2

theorem mass_nonneg (ψ : Wave M) : 0 ≤ mass ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A factorization of each local positive quadratic form. -/
structure Local (M : ℕ) where
  op : Face M → Wave M →ₗ[ℂ] Wave M
  C : ℝ
  C_nonneg : 0 ≤ C
  bounded : ∀ v ξ, mass (op v ξ) ≤ C * mass ξ
  locality : ∀ (v : Face M) (s : Sample M) (ξ η : Wave M),
    (∀ t, (model 1 v.1).Outside v s t → ξ t = η t) → op v ξ s = op v η s

def q (K : Local M) (v : Face M) (ψ : Wave M) : ℝ := mass (K.op v ψ)

def energy (K : Local M) (ψ : Wave M) : ℝ := ∑ v, q K v ψ

theorem energy_nonneg (K : Local M) (ψ : Wave M) : 0 ≤ energy K ψ :=
  Finset.sum_nonneg fun _ _ => mass_nonneg _

def mask (p : Prop) (z : ℂ) : ℂ := if p then z else 0

def cut (ℓ : ℕ) (b : Vertex M) (a : Colour) (ψ : Wave M) : Wave M :=
  fun s => mask ((model ℓ b).P s a) (ψ s)

def exterior (ℓ : ℕ) (b : Vertex M) (v : Face M) (a : Colour) (ψ : Wave M) : Wave M :=
  fun s => mask ((model ℓ b).T v s a) (ψ s)

theorem mask_sq (p : Prop) (z : ℂ) : ‖mask p z‖ ^ 2 = ‖z‖ ^ 2 * (ind p : ℝ) := by
  by_cases hp : p <;> simp [mask, ind, hp]

theorem mask_diff_sq (p r : Prop) (z : ℂ) :
    ‖mask p z - mask r z‖ ^ 2 = ‖z‖ ^ 2 * (sqDiff p r : ℝ) := by
  rw [sqDiff_eq]
  by_cases hp : p <;> by_cases hr : r <;> simp [mask, ind, hp, hr]

theorem commute (K : Local M) (ℓ : ℕ) (b : Vertex M) (v : Face M)
    (a : Colour) (ψ : Wave M) :
    K.op v (exterior ℓ b v a ψ) = exterior ℓ b v a (K.op v ψ) := by
  funext s
  by_cases h : (model ℓ b).T v s a
  · change _ = mask _ _
    rw [mask, if_pos h]
    apply K.locality
    intro t ht
    have h' := (Geometry.T_exterior (g := model ℓ b) ht a).mp h
    exact if_pos h'
  · change _ = mask _ _
    rw [mask, if_neg h]
    have hz : K.op v (exterior ℓ b v a ψ) s = K.op v 0 s := by
      apply K.locality
      intro t ht
      have h' := mt (Geometry.T_exterior (g := model ℓ b) ht a).mpr h
      exact if_neg h'
    rw [hz, map_zero]
    rfl

private theorem sum3_cast (f : Colour → ℕ) :
    (∑ a, (f a : ℝ)) = (sum3 f : ℝ) := by
  rw [Fin.sum_univ_three]
  simp [sum3]

private theorem total_cast {α : Type} [Fintype α] [DecidableEq α] (xs : List α)
    (hn : xs.Nodup) (hall : ∀ i, i ∈ xs) (f : α → ℕ) :
    (∑ i, (f i : ℝ)) = (total xs f : ℝ) := by
  have he : xs.toFinset = Finset.univ := by ext i; simp [hall]
  rw [← Nat.cast_sum, ← he, List.sum_toFinset f hn]
  rfl

theorem exterior_le (K : Local M) (ℓ : ℕ) (b : Vertex M) (v : Face M) (ψ : Wave M) :
    ∑ a, q K v (exterior ℓ b v a ψ) ≤ q K v ψ := by
  simp only [q, commute, mass, exterior, mask_sq]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  rw [← Finset.mul_sum, sum3_cast, sum3_unique Geometry.T_disjoint]
  apply mul_le_of_le_one_right (sq_nonneg _)
  exact_mod_cast ind_le_one _

private theorem norm_sq_bound (x y : ℂ) :
    ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
  have ht : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by
    simpa only [add_sub_cancel] using norm_add_le y (x-y)
  have hs := sq_le_sq' (by linarith [norm_nonneg y, norm_nonneg (x-y), norm_nonneg x]) ht
  nlinarith [sq_nonneg (‖y‖ - ‖x-y‖)]

theorem q_compare (K : Local M) (v : Face M) (ξ η : Wave M) :
    q K v ξ ≤ 2 * q K v η + 2 * K.C * mass (ξ - η) := by
  have h : q K v ξ ≤ 2 * q K v η + 2 * mass (K.op v (ξ - η)) := by
    unfold q mass
    rw [map_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => norm_sq_bound _ _
  linarith [K.bounded v (ξ - η)]

def errorMass (ℓ : ℕ) (b : Vertex M) (v : Face M) (ψ : Wave M) : ℝ :=
  ∑ s, ‖ψ s‖ ^ 2 * ((model ℓ b).errorAt s v : ℝ)

theorem errorMass_eq (ℓ : ℕ) (b : Vertex M) (v : Face M) (ψ : Wave M) :
    ∑ a, mass (cut ℓ b a ψ - exterior ℓ b v a ψ) = errorMass ℓ b v ψ := by
  simp only [mass, Pi.sub_apply, cut, exterior, mask_diff_sq, errorMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum, sum3_cast]
  rfl

/-- One face pays once everywhere and at most one additional time near the grid. -/
theorem face_bound (K : Local M) (ℓ : ℕ) (b : Vertex M) (v : Face M) (ψ : Wave M) :
    ∑ a, q K v (cut ℓ b a ψ) ≤ q K v ψ + ((ind ((model ℓ b).nearGrid v)) : ℝ) * q K v ψ +
      2 * K.C * errorMass ℓ b v ψ := by
  have he := exterior_le K ℓ b v ψ
  by_cases hv : (model ℓ b).nearGrid v
  · have h := Finset.sum_le_sum (s := Finset.univ)
      (fun a _ => q_compare K v (cut ℓ b a ψ) (exterior ℓ b v a ψ))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, errorMass_eq] at h
    rw [ind_true hv, Nat.cast_one, one_mul]
    linarith
  · have h (a : Colour) : cut ℓ b a ψ = exterior ℓ b v a ψ := by
      funext s
      simp only [cut, exterior, Geometry.P_iff_T_far hv]
    simpa only [h, ind_false hv, Nat.cast_zero, zero_mul, add_zero, errorMass,
      Geometry.errorAt_far hv, mul_zero, Finset.sum_const_zero] using he


/-! ## Expectations at a fixed translation -/

def prob (ψ : Wave M) (p : Sample M → Prop) : ℝ :=
  ∑ s, ‖ψ s‖ ^ 2 * (ind (p s) : ℝ)

theorem prob_nonneg (ψ : Wave M) (p : Sample M → Prop) : 0 ≤ prob ψ p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

def exceptionProb (ℓ : ℕ) (b : Vertex M) (ψ : Wave M) : ℝ :=
  prob ψ (fun s => (model ℓ b).Z s ∨ (model ℓ b).X s)

theorem retention_shift (hM : 8 ≤ M) (hℓ : ℓ ∣ M) (b : Vertex M) (ψ : Wave M) :
    mass ψ ≤ (∑ a, mass (cut ℓ b a ψ)) + exceptionProb ℓ b ψ := by
  simp only [mass, cut, mask_sq, exceptionProb, prob]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  rw [← Finset.mul_sum, sum3_cast, ← mul_add]
  apply le_mul_of_one_le_right (sq_nonneg _)
  have hr := Geometry.retention (separated hM hℓ b) s
  unfold Geometry.retained at hr
  exact_mod_cast hr

theorem error_shift (hM : 8 ≤ M) (hℓ : ℓ ∣ M) (b : Vertex M) (ψ : Wave M) :
    ∑ v, errorMass ℓ b v ψ ≤ 18 * exceptionProb ℓ b ψ := by
  unfold errorMass exceptionProb prob
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [← Finset.mul_sum, total_cast (faces M) (faces_nodup M) mem_faces, mul_left_comm 18]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact_mod_cast Torus.repair_bound hM hℓ b s

def nearCost (K : Local M) (ℓ : ℕ) (b : Vertex M) (ψ : Wave M) : ℝ :=
  ∑ v, (ind ((model ℓ b).nearGrid v) : ℝ) * q K v ψ

theorem energy_shift (K : Local M) (hM : 8 ≤ M) (hℓ : ℓ ∣ M) (b : Vertex M) (ψ : Wave M) :
    ∑ a, energy K (cut ℓ b a ψ) ≤ energy K ψ + nearCost K ℓ b ψ +
      36 * K.C * exceptionProb ℓ b ψ := by
  unfold energy nearCost
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum fun v _ => face_bound K ℓ b v ψ)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply add_le_add le_rfl
  have he := mul_le_mul_of_nonneg_left (error_shift hM hℓ b ψ)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) K.C_nonneg)
  linarith

/-! ## Averaging over the torus -/

def size (M : ℕ) : ℝ := (M : ℝ) * M

theorem size_nonneg (M : ℕ) : 0 ≤ size M := by unfold size; positivity

theorem const_sum (M : ℕ) (r : ℝ) : (∑ _ : Vertex M, r) = size M * r := by
  simp [Vertex, size, Fintype.card_prod]

theorem near_budget (K : Local M) (hℓ : ℓ ∣ M) (ψ : Wave M) :
    (ℓ : ℝ) * (∑ b, nearCost K ℓ b ψ) ≤ 54 * size M * energy K ψ := by
  unfold nearCost energy
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [← Finset.sum_mul, ← mul_assoc, total_cast (vertices M) (vertices_nodup M) mem_vertices]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
  unfold size
  exact_mod_cast near_count hℓ v

/-- The two budgets are on the original state. Only nonzero amplitudes
need witnesses for the local winner and its agreement across neighbours. -/
structure Inputs (K : Local M) (ψ : Wave M) (ℓ : ℕ) (B X : ℝ) where
  large : 8 ≤ M
  period : ℓ ∣ M
  normalized : mass ψ = 1
  bad : Sample M → List (Vertex M)
  winners : ∀ s, ψ s ≠ 0 → Winners s (bad s)
  badBudget : (∑ s, ‖ψ s‖ ^ 2 * ((bad s).length : ℝ)) ≤ B * energy K ψ
  ambiguity : (∑ b, prob ψ (model ℓ b).X) ≤ X * energy K ψ

variable {K : Local M} {ψ : Wave M} {B X : ℝ}

theorem Inputs.Z_budget (d : Inputs K ψ ℓ B X) :
    (ℓ : ℝ) * (∑ b, prob ψ (model ℓ b).Z) ≤ 18 * size M * (B * energy K ψ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left d.badBudget
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) (size_nonneg M)))
  unfold prob
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : ψ s = 0
  · simp [hs]
  rw [← Finset.mul_sum, mul_left_comm (ℓ : ℝ), mul_left_comm (18 * size M),
      total_cast (vertices M) (vertices_nodup M) mem_vertices]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold size
  exact_mod_cast Z_count d.period (d.winners s hs)

theorem Inputs.exception_budget (d : Inputs K ψ ℓ B X) :
    (ℓ : ℝ) * (∑ b, exceptionProb ℓ b ψ) ≤ size M * ((18 * B + X) * energy K ψ) := by
  have hM : 0 < M := Nat.lt_of_lt_of_le (by omega : 0 < 8) d.large
  have hsize : (ℓ : ℝ) ≤ size M := by
    unfold size
    exact_mod_cast (Nat.le_of_dvd hM d.period).trans (Nat.le_mul_of_pos_left M hM)
  have hx := mul_le_mul hsize d.ambiguity
    (Finset.sum_nonneg fun _ _ => prob_nonneg _ _) (size_nonneg M)
  have union (b : Vertex M) :
      exceptionProb ℓ b ψ ≤ prob ψ (model ℓ b).Z + prob ψ (model ℓ b).X := by
    unfold exceptionProb prob
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact_mod_cast ind_union ((model ℓ b).Z s) ((model ℓ b).X s)
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => union b)
    (Nat.cast_nonneg ℓ))
  rw [Finset.sum_add_distrib, mul_add]
  linarith [d.Z_budget]

/-- The cleared-denominator mass lower bound. -/
theorem Inputs.retained (d : Inputs K ψ ℓ B X) :
    size M * ((ℓ : ℝ) - (18 * B + X) * energy K ψ) ≤
      (ℓ : ℝ) * ∑ b, ∑ a, mass (cut ℓ b a ψ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => retention_shift d.large d.period b ψ)
  rw [const_sum, d.normalized, mul_one, Finset.sum_add_distrib] at h
  have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) ℓ)
  linarith [d.exception_budget]

/-- The cleared-denominator energy upper bound. -/
theorem Inputs.paid (d : Inputs K ψ ℓ B X) :
    (ℓ : ℝ) * (∑ b, ∑ a, energy K (cut ℓ b a ψ)) ≤
      size M * (energy K ψ * (ℓ + (54 + 36 * K.C * (18 * B + X)))) := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun b _ => energy_shift K d.large d.period b ψ)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, const_sum, ← Finset.mul_sum] at he
  have htotal := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) ℓ)
  have hbad := mul_le_mul_of_nonneg_left d.exception_budget K.C_nonneg
  linarith [near_budget K d.period ψ]


/-! ## Normalized branches and their physical support -/

def unitize (ξ : Wave M) : Wave M := ((Real.sqrt (mass ξ) : ℂ)⁻¹) • ξ

theorem mass_smul (z : ℂ) (ξ : Wave M) : mass (z • ξ) = ‖z‖ ^ 2 * mass ξ := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem energy_smul (K : Local M) (z : ℂ) (ξ : Wave M) :
    energy K (z • ξ) = ‖z‖ ^ 2 * energy K ξ := by
  simp only [energy, q, map_smul, mass_smul, Finset.mul_sum]

private theorem unit_factor (ξ : Wave M) :
    ‖(Real.sqrt (mass ξ) : ℂ)⁻¹‖ ^ 2 = (mass ξ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (mass_nonneg ξ)]

theorem unit_mass {ξ : Wave M} (hp : 0 < mass ξ) : mass (unitize ξ) = 1 := by
  rw [unitize, mass_smul, unit_factor, inv_mul_cancel₀ hp.ne']

theorem unit_energy (K : Local M) (ξ : Wave M) :
    energy K (unitize ξ) = energy K ξ / mass ξ := by
  rw [unitize, energy_smul, unit_factor, div_eq_mul_inv, mul_comm]

theorem branch_support {b : Vertex M} {a : Colour} {s : Sample M}
    (hs : unitize (cut ℓ b a ψ) s ≠ 0) : ψ s ≠ 0 ∧ (model ℓ b).P s a := by
  by_cases hp : (model ℓ b).P s a
  · refine ⟨fun hz => hs ?_, hp⟩
    simp [unitize, cut, mask, hp, hz]
  · exact (hs (by simp [unitize, cut, mask, hp])).elim

def occupation (s : Sample M) : ℕ :=
  (Finset.univ.filter fun e => s e = true).card

/-- The diagonal number operator in the occupation basis. -/
def Sector (k : ℕ) (ξ : Wave M) : Prop :=
  ∀ s, (occupation s : ℂ) * ξ s = (k : ℂ) * ξ s

theorem branch_sector {k : ℕ} (hn : Sector k ψ) (ℓ : ℕ) (b : Vertex M) (a : Colour) :
    Sector k (unitize (cut ℓ b a ψ)) := by
  intro s
  by_cases hs : unitize (cut ℓ b a ψ) s = 0
  · rw [hs, mul_zero, mul_zero]
  · rw [mul_right_cancel₀ (branch_support hs).1 (hn s)]

theorem branch_empty_bridge {b x : Vertex M} {a : Colour} {s : Sample M} {e : Edge M}
    (hs : unitize (cut ℓ b a ψ) s ≠ 0)
    (hx : grid ℓ b x) (hi : x = e.1 ∨ x = endpoint e)
    (h1 : colour e.1 ≠ a) (h2 : colour (endpoint e) ≠ a) : s e = false := by
  apply Geometry.P_empty_edge (branch_support hs).2 (x := x) hx hi
  intro y hy
  rcases hy with rfl | rfl
  · exact h1
  · exact h2

/-! ## Interface to the finite comparison theorem -/

abbrev Branch (M : ℕ) := Vertex M × Colour

theorem Inputs.size_pos (d : Inputs K ψ ℓ B X) : 0 < size M := by
  have h : 0 < M := Nat.lt_of_lt_of_le (by omega : 0 < 8) d.large
  unfold size
  positivity

/-- The remaining premise concerns placement of each nonzero normalized
branch. All weights and costs, including the case of a zero branch, are
constructed from the original state. -/
def Inputs.sweep (d : Inputs K ψ ℓ B X) {accept : ℝ → Prop}
    (place : ∀ b a, 0 < mass (cut ℓ b a ψ) → accept (energy K (unitize (cut ℓ b a ψ)))) :
    Sweep (18*B + X) (54 + 36*K.C*(18*B + X)) (energy K ψ) ℓ accept := by
  let ξ : Branch M → Wave M := fun p => cut ℓ p.1 p.2 ψ
  let w : Branch M → ℝ := fun p => mass (ξ p) / size M
  let price : Branch M → ℝ := fun p => energy K (unitize (ξ p))
  let e := (Fintype.equivFin (Branch M)).symm
  have hn := d.size_pos
  refine {
    n := Fintype.card (Branch M)
    w := fun i => w (e i)
    price := fun i => price (e i)
    nonneg := fun _ => div_nonneg (mass_nonneg _) hn.le
    retained := ?_
    paid := ?_
    realize := ?_
  }
  · rw [e.sum_comp w]
    unfold w
    rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hn, Fintype.sum_prod_type, mul_comm _ (size M)]
    exact d.retained
  · have hp (p : Branch M) : w p * price p ≤ energy K (ξ p) / size M := by
      unfold w price
      rw [unit_energy]
      by_cases hm : mass (ξ p) = 0
      · rw [hm, zero_div, zero_mul]
        exact div_nonneg (energy_nonneg _ _) hn.le
      · apply le_of_eq
        field_simp
    rw [e.sum_comp (fun p => w p * price p)]
    apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hp p)
      (Nat.cast_nonneg (α := ℝ) ℓ))
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ hn, Fintype.sum_prod_type, mul_comm _ (size M)]
    exact d.paid
  · intro i hi
    exact place (e i).1 (e i).2 ((div_pos_iff_of_pos_right hn).mp hi)


/-! ## Reduction of the ambiguity input to ordered-pair tests -/

/-- A rectangle and an ordered pair of distinct colours. -/
abbrev Test := Bool × {ad : Colour × Colour // ¬ ad.1 = ad.2}

theorem test_card : Fintype.card Test = 12 := by
  let diag : {ad : Colour × Colour // ad.1 = ad.2} ≃ Colour :=
    { toFun := fun ad => ad.1.1
      invFun := fun a => ⟨(a, a), rfl⟩
      left_inv := by rintro ⟨⟨a, d⟩, h⟩; simp at h; subst d; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_prod, Fintype.card_subtype_compl (fun ad : Colour × Colour => ad.1 = ad.2),
      Fintype.card_congr diag, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

def twoPass (ℓ : ℕ) (b : Vertex M) (c : Test) (s : Sample M) : Prop :=
  (model ℓ b).passesRect s c.1 c.2.1.1 ∧ (model ℓ b).passesRect s c.1 c.2.1.2

theorem ambiguity_pairs (ψ : Wave M) (ℓ : ℕ) (R : ℝ)
    (pair : ∀ c : Test, (∑ b, prob ψ (twoPass ℓ b c)) ≤ R) :
    (∑ b, prob ψ (model ℓ b).X) ≤ 12 * R := by
  have pointwise (b : Vertex M) (s : Sample M) :
      ind ((model ℓ b).X s) ≤ ∑ c : Test, ind (twoPass ℓ b c s) := by
    apply ind_le
    rintro ⟨i, a, d, ne, ha, hd⟩
    let c : Test := (i, ⟨(a, d), ne⟩)
    have hc : twoPass ℓ b c s := ⟨ha, hd⟩
    apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
    rw [ind_true hc]
  have one (b : Vertex M) :
      prob ψ (model ℓ b).X ≤ ∑ c : Test, prob ψ (twoPass ℓ b c) := by
    unfold prob
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro s _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact_mod_cast pointwise b s
  apply le_trans (Finset.sum_le_sum fun b _ => one b)
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum fun c _ => pair c)
  rw [Finset.sum_const, Finset.card_univ, test_card, nsmul_eq_mul, Nat.cast_ofNat]

/-- The numerical constant obtained from a conditional test bound summed
over starts, the positive-excess budget, and the incidence form estimate. -/
theorem ambiguity_budget {g k f : ℝ} (hg : 0 < g) (hk : 0 ≤ k)
    (hexcess : 1 ≤ k * f) (hform : g * f ≤ energy K ψ)
    (htail : size M * (18/19 : ℝ) ^ (M/128) ≤ 1)
    (pair : ∀ c : Test, (∑ b, prob ψ (twoPass ℓ b c)) ≤
      size M * (18/19 : ℝ) ^ (M/128) + 2793 * f) :
    (∑ b, prob ψ (model ℓ b).X) ≤ 12 * (k + 2793) / g * energy K ψ := by
  apply le_trans (ambiguity_pairs ψ ℓ _ pair)
  calc
    _ ≤ 12 * (k + 2793) * f := by linarith
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hg]
      have h := mul_le_mul_of_nonneg_left hform
        (by positivity : (0 : ℝ) ≤ 12 * (k + 2793))
      linarith

open Filter Topology

/-- The exponential remainder is eventually at most the reciprocal number
of translations, including the floor in the number of tests. -/
theorem eventual_tail :
    ∀ᶠ m : ℕ in atTop, size m * (18 / 19 : ℝ) ^ (m / 128) ≤ 1 := by
  have hd : Tendsto (fun m : ℕ => m / 128) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (128 * n)] with m hm
    omega
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0 : ℝ) ≤ 18 / 19) (by norm_num)).comp hd
  have hs := h.const_mul ((256 : ℝ) ^ 2)
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop 128, hs.eventually (gt_mem_nhds zero_lt_one)] with m hm hsmall
  have hM : (m : ℝ) ≤ 256 * ((m / 128 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 256 * (m / 128) by omega)
  change (256 : ℝ) ^ 2 * (((m / 128 : ℕ) : ℝ) ^ 2 * (18 / 19 : ℝ) ^ (m / 128)) < 1 at hsmall
  apply le_trans _ hsmall.le
  rw [← mul_assoc, ← mul_pow, size, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hM 2) (by positivity)

/-- A usable normalized branch with the number eigenvalue of the input.
Its support satisfies `branch_empty_bridge` on every cut bridge. -/
theorem Inputs.select_branch (d : Inputs K ψ ℓ B X) {k : ℕ} (hs : Sector k ψ)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hsize : (18 * B + X) * energy K ψ < ℓ) :
    ∃ (b : Vertex M) (a : Colour), 0 < mass (cut ℓ b a ψ) ∧
      mass (unitize (cut ℓ b a ψ)) = 1 ∧ Sector k (unitize (cut ℓ b a ψ)) ∧
      energy K (unitize (cut ℓ b a ψ)) * (ℓ - (18 * B + X) * energy K ψ) ≤
        energy K ψ * (ℓ + (54 + 36 * K.C * (18 * B + X))) := by
  let selected : ℝ → Prop := fun r =>
    ∃ b a, 0 < mass (cut ℓ b a ψ) ∧ energy K (unitize (cut ℓ b a ψ)) = r
  let cuts := d.sweep (accept := selected) (fun b a hp => ⟨b, a, hp, rfl⟩)
  have he := energy_nonneg K ψ
  have hc := K.C_nonneg
  have hl : 0 < (ℓ : ℝ) := lt_of_le_of_lt (by positivity) hsize
  obtain ⟨_, ⟨b, a, hp, rfl⟩, bound⟩ := cuts.select he (by positivity) hl hsize
  exact ⟨b, a, hp, unit_mass hp, branch_sector hs ℓ b a, bound⟩

end Kagome.Endpoint.Localization
