import Kagome.Endpoint.LocalSpinMap

/-!
A Gram factor of the XXZ triangle on the original spin space.

The raising and lowering terms of the extremal triangle use the all-empty
and all-occupied output rows. For each cyclic pair (i,j) the extra pair
term uses the two rows with i empty and j occupied. The five terms thus
have disjoint support, even for a wave entangled with the exterior.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.LocalSpin
open Spin Finset
open Plateau (form form_add form_smul)
open Variational (up3 dn3 pairs high low split_gram localXXZ)

variable {E : Type} [DecidableEq E] (i j k : E)

private def highOp : Op E where
  toFun := high i j k
  map_add' p q := by funext w; simp only [high, Pi.add_apply]; split <;> simp
  map_smul' c p := by funext w; simp only [high, Pi.smul_apply, RingHom.id_apply]; split <;> simp

/-- Removing the first particle of each cyclic pair separates the three pair terms. -/
def pack (a b : ℂ) : Op E :=
  a • (up3 i j k * (1 - highOp i j k)) +
  a • (dn3 i j k * highOp i j k) +
  b • (raise i * number j) + b • (raise j * number k) + b • (raise k * number i)

theorem pack_apply (a b : ℂ) (p : State E) (w : Finset E) :
    pack i j k a b p w =
      a * up3 i j k (low i j k p) w + a * dn3 i j k (high i j k p) w +
      b * raise i (number j p) w + b * raise j (number k p) w + b * raise k (number i p) w := rfl

set_option maxHeartbeats 1000000 in
private theorem packed_row (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a b : ℂ) (p : State E) (w : Finset E) :
    Complex.normSq (pack i j k a b p w) =
      Complex.normSq (a * up3 i j k (low i j k p) w) +
      Complex.normSq (a * dn3 i j k (high i j k p) w) +
      Complex.normSq (b * raise i (number j p) w) +
      Complex.normSq (b * raise j (number k p) w) +
      Complex.normSq (b * raise k (number i p) w) := by
  rw [pack_apply]
  by_cases hi : i ∈ w <;> by_cases hj : j ∈ w <;> by_cases hk : k ∈ w <;>
    simp [up3,dn3,raise_apply,lower_apply,number_apply,low,high,hi,hj,hk,
      ij,jk,ki,ij.symm,jk.symm,ki.symm]

variable [Fintype E]

theorem raise_mass (p : State E) : mass (raise i p) = mass (number i p) := by
  apply Complex.ofReal_injective
  rw [← bra_self, ← adjoint, ← Module.End.mul_apply, lower_raise, one_square]

theorem pair_form (p : State E) : form (number i * number j) p = mass (raise i (number j p)) := by
  change (bra p ((number i * number j) p)).re = _
  rw [pair_square, Complex.ofReal_re, raise_mass, Module.End.mul_apply]

theorem pack_mass (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (a b : ℂ) (p : State E) :
    mass (pack i j k a b p) =
      Complex.normSq a * form (dn3 i j k * up3 i j k - pairs i j k) p +
      Complex.normSq b * form (pairs i j k) p := by
  rw [split_gram _ _ _ ij jk ki, pairs, form_add, form_add, pair_form, pair_form, pair_form]
  simp only [mass, packed_row _ _ _ ij jk ki, map_mul, sum_add_distrib, ← mul_sum]
  ring

def factor (Δ : ℝ) : Op E := pack i j k (Real.sqrt (1/2)) (Real.sqrt (Δ + 1/2))

theorem factor_mass (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) {Δ : ℝ}
    (hΔ : -(1/2) ≤ Δ) (p : State E) :
    mass (factor i j k Δ p) = form (localXXZ Δ i j k) p := by
  have e : localXXZ Δ i j k =
      ((1/2:ℝ):ℂ) • (dn3 i j k * up3 i j k - pairs i j k) +
      ((Δ+1/2:ℝ):ℂ) • pairs i j k := by
    unfold localXXZ
    push_cast
    module
  rw [e, form_add, form_smul, form_smul, factor, pack_mass i j k ij jk ki,
    Complex.normSq_ofReal, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2),
    Real.mul_self_sqrt (by linarith : 0 ≤ Δ + 1/2)]

/-- Configurations agreeing on the exterior of the selected triangle. -/
def sameExterior (s t : Finset E) : Prop :=
  ∀ l, l ≠ i → l ≠ j → l ≠ k → (l ∈ s ↔ l ∈ t)

omit [Fintype E] in
theorem factor_local (Δ : ℝ) (p q : State E) (w : Finset E)
    (h : ∀ t, sameExterior i j k w t → p t = q t) :
    factor i j k Δ p w = factor i j k Δ q w := by
  have ai : p (insert i w) = q (insert i w) :=
    h _ (by intro l hi _ _; simp [hi])
  have aj : p (insert j w) = q (insert j w) :=
    h _ (by intro l _ hj _; simp [hj])
  have ak : p (insert k w) = q (insert k w) :=
    h _ (by intro l _ _ hk; simp [hk])
  have di : p (w.erase i) = q (w.erase i) :=
    h _ (by intro l hi _ _; simp [hi])
  have dj : p (w.erase j) = q (w.erase j) :=
    h _ (by intro l _ hj _; simp [hj])
  have dk : p (w.erase k) = q (w.erase k) :=
    h _ (by intro l _ _ hk; simp [hk])
  simp only [factor,pack_apply,up3,dn3,LinearMap.add_apply,Pi.add_apply,raise_apply,
    lower_apply,number_apply,low,high,Pi.sub_apply,ai,aj,ak,di,dj,dk]

theorem form_eq (Δ : ℝ) (p : State E) :
    form (localXXZ Δ i j k) p = 1/2 * mass (Q i j k p) + Δ * form (pairs i j k) p := by
  rw [localXXZ,form_add,← Complex.ofReal_one,← Complex.ofReal_ofNat,← Complex.ofReal_div,
    form_smul,form_smul]
  change 1/2 * (bra p (Qdag i j k (Q i j k p))).re + _ = _
  rw [Q_adjoint,bra_self,Complex.ofReal_re]

private theorem three_squares (x y z : ℂ) :
    Complex.normSq (x + y + z) ≤ 3 * (Complex.normSq x + Complex.normSq y + Complex.normSq z) := by
  simp only [Complex.normSq_eq_norm_sq]
  have h := (norm_add_le (x+y) z).trans (add_le_add (norm_add_le x y) le_rfl)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith [sq_nonneg (‖x‖ - ‖y‖),sq_nonneg (‖y‖ - ‖z‖),sq_nonneg (‖z‖ - ‖x‖)]

theorem number_le (p : State E) : mass (number i p) ≤ mass p := by
  apply sum_le_sum
  intro w _
  by_cases hi : i ∈ w
  · simp [number_apply,hi]
  · simpa [number_apply,hi] using Complex.normSq_nonneg (p w)

theorem Q_le (p : State E) : mass (Q i j k p) ≤ 9 * mass p := by
  have aux : mass (Q i j k p) ≤
      3 * (mass (raise i p) + mass (raise j p) + mass (raise k p)) := by
    simp only [mass,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun w _ => three_squares (raise i p w) (raise j p w) (raise k p w)
  rw [raise_mass,raise_mass,raise_mass] at aux
  linarith [number_le i p, number_le j p, number_le k p]

theorem pairs_range (p : State E) :
    0 ≤ form (pairs i j k) p ∧ form (pairs i j k) p ≤ 3 * mass p := by
  rw [pairs,form_add,form_add,pair_form,pair_form,pair_form,raise_mass,raise_mass,raise_mass]
  constructor
  · exact add_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (mass_nonneg _)
  · linarith [number_le i (number j p),number_le j (number k p),number_le k (number i p),
      number_le i p,number_le j p,number_le k p]

/-- A uniform upper bound, independent of the torus size. -/
def bound (Δ : ℝ) : ℝ := 9/2 + 3 * |Δ|

theorem bound_nonneg (Δ : ℝ) : 0 ≤ bound Δ := by unfold bound; positivity

theorem form_le (Δ : ℝ) (p : State E) :
    form (localXXZ Δ i j k) p ≤ bound Δ * mass p := by
  have e := pairs_range i j k p
  have h := mul_le_mul (le_abs_self Δ) e.2 e.1 (abs_nonneg _)
  rw [form_eq,bound]
  linarith [Q_le i j k p]

/-- The local incidence constant stays positive on the open anisotropy range. -/
def gap (Δ : ℝ) : ℝ := min (1/2) (1/2 + Δ)

theorem gap_pos {Δ : ℝ} (hΔ : -(1/2) < Δ) : 0 < gap Δ := by
  exact lt_min (by norm_num) (by linarith)

theorem incidence_le_form (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (Δ : ℝ) (p : State E) :
    gap Δ * mass (Q i j k p) ≤ form (localXXZ Δ i j k) p := by
  rw [form_eq,gap]
  rcases le_total 0 Δ with hp | hn
  · rw [min_eq_left (by linarith : (1/2:ℝ) ≤ 1/2 + Δ)]
    exact le_add_of_nonneg_right (mul_nonneg hp (pairs_range i j k p).1)
  · rw [min_eq_right (by linarith : 1/2 + Δ ≤ 1/2)]
    have ht := Variational.triangle_pos i j k ij jk ki (le_refl (-(1/2 : ℝ))) p
    rw [form_eq] at ht
    have hb : form (pairs i j k) p ≤ mass (Q i j k p) := by linarith
    linarith [mul_le_mul_of_nonpos_left hb hn]

end Kagome.Endpoint.LocalSpin
