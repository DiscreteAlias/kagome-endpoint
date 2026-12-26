import Kagome.Endpoint.Stitch

/-!
Conditional states for possibly entangled spin configurations. The bra and
the unnormalized mass are computed on the full configuration space, even
after conditioning. No conditional state is required to be nonzero here.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.CellEnergy
open Spin Variational Finset
open scoped ComplexConjugate
variable {E : Type} [DecidableEq E] {S T : Finset E} {p q : State E} {k : ℕ}

/-- Retain the sites in S and fix the exterior occupation pattern t. -/
def slice (S : Finset E) (p : State E) (t : Finset E) : State E :=
  fun s => if s ⊆ S then p (s ∪ t) else 0

theorem slice_on (S : Finset E) (p : State E) (t : Finset E) :
    On S (slice S p t) :=
  fun _ a => by_contra (fun h => a (if_neg h))

theorem slice_eq (t : Finset E) (p : State E) {s : Finset E} (h : s ⊆ S) :
    slice S p t s = p (s ∪ t) := if_pos h

theorem slice_sector (sec : Sector k p) (w S : Finset E) (hw : p w ≠ 0) :
    Sector (w ∩ S).card (slice S p (w \ S)) := by
  have hwk : w.card = k := by_contra fun he => hw (sec _ he)
  intro s hs
  by_cases sub : s ⊆ S
  · have d : Disjoint s (w \ S) := disjoint_left.mpr
      fun _ h ht => (mem_sdiff.mp ht).2 (sub h)
    rw [slice_eq _ _ sub]
    apply sec
    rw [card_union_of_disjoint d]
    have := card_inter_add_card_sdiff w S
    omega
  · exact if_neg sub

theorem slice_ne (w S : Finset E) (hw : p w ≠ 0) : slice S p (w \ S) ≠ 0 := by
  intro h
  have g : slice S p (w \ S) (w ∩ S) = 0 := congrFun h _
  rw [slice_eq _ _ inter_subset_right,
      show w ∩ S ∪ w \ S = w by ext; simp; tauto] at g
  exact hw g

theorem disjoint_partition (d : Disjoint S T) {w : Finset E} (sub : w ⊆ S ∪ T) :
    w \ S = w ∩ T := by
  ext i
  simp only [mem_sdiff,mem_inter]
  have a : i ∈ w → i ∈ S ∨ i ∈ T := fun h => mem_union.mp (sub h)
  have b : i ∈ S → i ∉ T := fun h => disjoint_left.mp d h
  tauto

theorem sum_partition {α : Type} [AddCommMonoid α] (d : Disjoint S T) (F : Finset E → α) :
    ∑ w ∈ (S ∪ T).powerset, F w = ∑ t ∈ T.powerset, ∑ s ∈ S.powerset, F (s ∪ t) := by
  rw [← sum_product']
  refine sum_bij' (fun w _ => (w \ S,w ∩ S)) (fun r _ => r.2 ∪ r.1) ?_ ?_ ?_ ?_ ?_
  · intro w h
    change (w \ S,w ∩ S) ∈ T.powerset ×ˢ S.powerset
    rw [disjoint_partition d (mem_powerset.mp h)]
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro r h
    obtain ⟨ht,hs⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hs) (mem_powerset.mp ht))
  · intro w _
    change (w ∩ S) ∪ w \ S = w
    ext
    simp
    tauto
  · rintro ⟨t,s⟩ h
    obtain ⟨ht,hs⟩ := mem_product.mp h
    have a : s ⊆ S := mem_powerset.mp hs
    have b : t ⊆ T := mem_powerset.mp ht
    apply Prod.ext
    · change (s ∪ t) \ S = t
      ext i
      simp only [mem_sdiff,mem_union]
      have m : i ∈ s → i ∈ S := fun h => a h
      have n : i ∈ t → i ∉ S := fun h => disjoint_left.mp d.symm (b h)
      tauto
    · change (s ∪ t) ∩ S = s
      ext i
      simp only [mem_inter,mem_union]
      have m : i ∈ s → i ∈ S := fun h => a h
      have n : i ∈ t → i ∉ S := fun h => disjoint_left.mp d.symm (b h)
      tauto
  · intro w _
    change F w = F ((w ∩ S) ∪ w \ S)
    congr 1
    ext
    simp
    tauto

theorem slice_raise (p : State E) {i : E} (hi : i ∈ S) {t : Finset E} (h : i ∉ t) :
    slice S (raise i p) t = raise i (slice S p t) := by
  funext s
  have e : insert i s ∪ t = insert i (s ∪ t) := by ext; simp
  by_cases hs : s ⊆ S <;> simp [slice,raise_apply,h,hi,e,insert_subset_iff,hs]

theorem slice_number (S : Finset E) (p : State E) {i : E} {t : Finset E} (h : i ∉ t) :
    slice S (number i p) t = number i (slice S p t) := by
  funext s
  by_cases hs : s ⊆ S <;> simp [slice,number_apply,h,hs]

theorem slice_raise_off (hp : On (S ∪ T) p)
    {i : E} (hi : i ∉ T) {t : Finset E} (ht : t ∈ T.powerset) :
    slice S (raise i p) t = raise i (slice S p t) := by
  by_cases h : i ∈ S
  · exact slice_raise _ h (fun m => hi (mem_powerset.mp ht m))
  rw [(hp.frozen (notMem_union.mpr ⟨h,hi⟩)).raise_zero, ((slice_on S p t).frozen h).raise_zero]
  funext s
  simp [slice]

variable [Fintype E]

theorem slice_bra (d : Disjoint S T) (hp : On (S ∪ T) p) (q : State E) :
    bra p q = ∑ t ∈ T.powerset, bra (slice S p t) (slice S q t) := by
  rw [bra_on hp,sum_partition d]
  apply sum_congr rfl
  intro t ht
  rw [bra_on (slice_on S p t)]
  apply sum_congr rfl
  intro s hs
  rw [slice_eq _ _ (mem_powerset.mp hs),slice_eq _ _ (mem_powerset.mp hs)]

omit [DecidableEq E] in
theorem mass_on (hp : On S p) :
    mass p = ∑ s ∈ S.powerset, Complex.normSq (p s) := by
  symm
  apply sum_subset (subset_univ _)
  intro s _ hs
  have h : p s = 0 := by_contra fun hn => hs (mem_powerset.mpr (hp _ hn))
  rw [h,map_zero]

theorem weighted (d : Disjoint S T) (p : State E) (F : State E → ℝ) :
    (∑ w ∈ (S ∪ T).powerset, Complex.normSq (p w) * F (slice S p (w \ S))) =
    ∑ t ∈ T.powerset, mass (slice S p t) * F (slice S p t) := by
  rw [sum_partition d]
  apply sum_congr rfl
  intro t ht
  rw [mass_on (slice_on S p t),sum_mul]
  apply sum_congr rfl
  intro s hs
  have a := mem_powerset.mp hs
  have b := mem_powerset.mp ht
  have e : (s ∪ t) \ S = t := by
    ext i
    simp only [mem_sdiff,mem_union]
    have m : i ∈ s → i ∈ S := fun h => a h
    have n : i ∈ t → i ∉ S := fun h => disjoint_left.mp d.symm (b h)
    tauto
  rw [e,slice_eq _ _ a]

end Kagome.Endpoint.CellEnergy
