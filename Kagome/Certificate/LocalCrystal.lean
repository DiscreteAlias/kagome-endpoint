import Kagome.Certificate.LocalTriangle

/-! Exactly which sides can be omitted in a contraction? If the ring is
in the crystal and the bridge empty, every triangle entry vanishes,
including the block that would move a flip from this ring to the bridge. -/

set_option autoImplicit false

namespace Kagome.Certificate.Local

private theorem zero_masks (f : Nat → Int) (h : ∀ m : Fin 64, f m = 0) :
    ((List.range 64).map f).sum = 0 := by
  suffices ∀ xs : List Nat, (∀ m ∈ xs, m < 64) → (xs.map f).sum = 0 from
    this (List.range 64) (fun _ hm => List.mem_range.mp hm)
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons m xs ih =>
    intro hm
    rw [List.forall_mem_cons] at hm
    rw [List.map_cons, List.sum_cons, h ⟨m,hm.1⟩, ih hm.2, Int.add_zero]

private theorem insert_lower (j k m i : Nat) :
    insertH j k m i = basis j m * lowerAt k i m := by
  by_cases h : m &&& (1 <<< i) = 0 <;> simp [insertH, occupied, inserted, lowerAt, h]

/-- The output of a bridge-to-ring hop never has the alternating label.
Thus a list of possible bras may omit unchanged rings. -/
theorem create_crystal (s : Fin 6) (j : Nat) :
    matrixElement (.create s) j 0 = ⟨0,0,0⟩ := by
  rw [matrixElement_eq, occupancy]
  have z : ∀ m : Fin 64, maskH (.create s) j 0 m = 0 := by
    intro m
    simp only [maskH, ends, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      Int.add_zero, insert_lower, ← Int.mul_add]
    rw [nextSite, (crystal_side s m).1, Int.mul_zero]
  rw [zero_masks _ z, zero_masks _ (fun _ => rfl)]

theorem side_symmetric (s : Fin 6) (j k : Nat) :
    ringSideH s j k = ringSideH s k j ∧ ringSideP s j k = ringSideP s k j := by
  unfold ringSideH sideH ringSideP edgeP
  rw [sum_add, sum_add, edge_symmetric j k s]
  simp only [Int.mul_comm (basis j _) (basis k _), and_self]

set_option maxHeartbeats 4000000 in
private theorem alternating_cancel : ∀ (s : Fin 6) (m : Fin 64),
    ringCount m s * basis 0 m +
      (if occupied m s != occupied m (nextSite s) then basis 0 (exchanged m s) else 0) = 0 := by
  decide +kernel

theorem ring_side_crystal (s : Fin 6) (j : Nat) :
    ringSideH s j 0 = 0 ∧ ringSideP s j 0 = 0 := by
  constructor <;> apply zero_masks <;> intro m
  · have h := congrArg (fun x => basis j m * x) (alternating_cancel s m)
    dsimp only at h
    rw [Int.mul_add, Int.mul_left_comm _ (ringCount m s), Int.mul_zero] at h
    unfold sideH edgeH
    split <;> simp_all
  · unfold edgeP
    split
    next h =>
      simp only [Bool.and_eq_true] at h
      have z := (crystal_side s m).2 (bne_iff_ne.mp h.1) (bne_iff_ne.mp h.2)
      simp [z]
    · rfl

/-- An unchanged ring and empty bridge annihilate the local form
in either argument, whatever the other ring label and bridge bit. -/
theorem triangle_crystal (s : Fin 6) (j : Nat) (c : Bool) :
    triangle kinetic s 0 j false c = 0 ∧ triangle density s 0 j false c = 0 ∧
    triangle kinetic s j 0 c false = 0 ∧ triangle density s j 0 c false = 0 := by
  cases c with
  | false =>
    obtain ⟨a,b⟩ := ring_side_crystal s j
    obtain ⟨u,v⟩ := side_symmetric s 0 j
    rw [(triangle_empty s 0 j).1, (triangle_empty s 0 j).2,
      (triangle_empty s j 0).1, (triangle_empty s j 0).2, u, v, a, b]
    exact ⟨rfl,rfl,rfl,rfl⟩
  | true =>
    rw [(triangle_remove s 0 j).1, (triangle_remove s 0 j).2,
      (triangle_create s j 0).1, (triangle_create s j 0).2, create_crystal]
    exact ⟨rfl,rfl,rfl,rfl⟩

end Kagome.Certificate.Local
