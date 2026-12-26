import Kagome.Endpoint.Physical
import Kagome.Endpoint.Density

/-!
# Finite changes in the periodic crystal

An isolated plane witness is moved into the target by `Patch.transfer`.
Complete the unchanged background once for the fixed-excess comparison, or
move each copy into its own square for the positive-density comparison.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint

open Spin Finset Variational Filter
open Plateau (Spins cellsOf)

variable {n m L : ℕ} {Δ e : ℝ}

namespace Patch

/-- A signed coordinate in the radius bound becomes a nonnegative offset in
a compatible half-open interval after adding the radius. -/
private theorem offset {R : ℕ} {z : ℤ} (h : z.natAbs ≤ R) :
    ∃ i : Fin (3 * (R + 1)), (i.val : ZMod L) = (R : ZMod L) + (z : ZMod L) := by
  have hn : 0 ≤ (R : ℤ) + z := by omega
  let i : Fin (3 * (R + 1)) := ⟨((R : ℤ) + z).toNat, by omega⟩
  have he : (i.val : ℤ) = (R : ℤ) + z := Int.toNat_of_nonneg hn
  refine ⟨i, ?_⟩
  have hf := congrArg (fun a : ℤ => (a : ZMod L)) he
  simpa using hf

/-- The diagonal translation leaves the hue unchanged. Every guarded
centre lies in the corresponding translated half-open square. -/
theorem guarded_box (w : Patch m Δ e) (x : Sq L) :
    w.C.image (point (x + ((w.radius, w.radius) : Sq L))) ⊆ Density.box (3 * (w.radius + 1)) x := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  have bounds := w.bounds (mem_union_left _ (mem_union_left _ hz))
  obtain ⟨i, hi⟩ := offset (L := L) bounds.1
  obtain ⟨j, hj⟩ := offset (L := L) bounds.2
  refine mem_image.mpr ⟨(i, j), mem_univ _, ?_⟩
  simp only [point, hi, hj]
  rw [add_assoc]
  rfl

/-- The guard square is fixed by the finite witness and independent of the
target torus and of the number of repetitions. -/
theorem fits (w : Patch 1 Δ e) : ∃ b r : ℕ, 0 < b ∧ 3 ∣ b ∧ Density.Fits b r Δ e := by
  refine ⟨3 * (w.radius + 1), w.C.card, by omega, dvd_mul_right _ _, 2 * w.radius, ?_⟩
  intro n hn x hx
  let y : Sq (side n) := x + ((w.radius, w.radius) : Sq (side n))
  have hy : hue (side_three n) y = 0 := by
    rw [show y = x + ((w.radius, w.radius) : Sq (side n)) from rfl, map_add, hx, zero_add]
    exact sub_self _
  have big : 2 * w.radius < side n := by unfold side; omega
  exact ⟨w.C.image (point y), w.S.image (siteMap y), w.guarded_box x,
    card_image_iff.mpr (w.centres y big), fun _ h => w.colour y (side_three n) hy h,
    w.guarded y, w.transfer y big⟩

/-- Restore the full crystal outside the image of the guarded patch. Its
occupation is exactly the missing background count. -/
theorem periodic_of_radius (w : Patch m Δ e) (big : 2 * w.radius < side n) :
    e ∈ periodic n m Δ := by
  let d := side_three n
  let x : Sq (side n) := 0
  let C := w.C.image (point x)
  let R := cellsOf (hue d) 0 \ C
  have hc : C.card = w.C.card := card_image_iff.mpr (w.centres x big)
  have mono : ∀ y ∈ C, hue d y = 0 := fun _ h => w.colour x d (map_zero _) h
  have sub : C ⊆ cellsOf (hue d) 0 := fun y h => mem_filter.mpr ⟨mem_univ _, mono y h⟩
  have rest : ∀ y ∈ R, hue d y = 0 := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have dis : Disjoint C R := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have apart := separate (hue d) (hue_ex d) (hue_ey d) (w.guarded x)
    (rings_covers (ex (side n)) (ey (side n)) R) dis
    (fun y h z k => (mono y h).trans (rest z k).symm)
  have all := (w.transfer x big).plus
    (remaining_rings _ _ R Δ (hue d) (hue_ex d) (hue_ey d) rest) apart
  have count : w.C.card + m + R.card = volume n / 9 + m := by
    have hr : R.card + C.card = (cellsOf (hue d) 0).card := card_sdiff_add_card_eq_card sub
    have hq := Plateau.spin_count (ex (side n)) (hue d) (hue_ex d) 0
    unfold volume
    omega
  rw [count, add_zero] at all
  exact ⟨_, all⟩

theorem eventually_periodic (w : Patch m Δ e) :
    ∀ᶠ n in atTop, e ∈ periodic n m Δ := by
  filter_upwards [eventually_ge_atTop (2 * w.radius)] with n hn
  exact w.periodic_of_radius (by unfold side; omega)

/-- A single patch gives an eventual upper bound and ensures the target
sector is nonempty, so its infimum is bounded below by zero. -/
theorem eventually_bounds (w : Patch m Δ e) (h : -(1/2) ≤ Δ) :
    ∀ᶠ n in atTop, 0 ≤ E n m Δ ∧ E n m Δ ≤ e := by
  filter_upwards [w.eventually_periodic] with n hn
  have hb : BddBelow (periodic n m Δ) := ⟨0, fun _ he => periodic_nonneg h he⟩
  exact ⟨le_csInf ⟨e, hn⟩ (fun _ he => periodic_nonneg h he), csInf_le hb hn⟩

end Patch

/-- Choose a single near-optimal plane patch before increasing the side. -/
theorem eventually_E_lt (h : -(1/2) ≤ Δ) (hne : (plane m Δ).Nonempty)
    {a : ℝ} (ha : ε m Δ < a) : ∀ᶠ n in atTop, E n m Δ < a := by
  obtain ⟨e, ⟨w⟩, he⟩ := exists_lt_of_csInf_lt hne ha
  filter_upwards [w.eventually_bounds h] with n hn
  exact hn.2.trans_lt he

/-- The upper limit comparison needs no quantitative cut assumptions. -/
theorem limsup_E_le (h : -(1/2) ≤ Δ) (hne : (plane m Δ).Nonempty) :
    Filter.limsup (fun n => E n m Δ) atTop ≤ ε m Δ := by
  apply le_csInf hne
  intro e he
  obtain ⟨w⟩ := he
  have bounds := w.eventually_bounds h
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    (bounds.mono fun _ hn => hn.1)) (bounds.mono fun _ hn => hn.2)

end Kagome.Endpoint

