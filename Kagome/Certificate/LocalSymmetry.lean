import Kagome.Certificate.LocalMasks

/-! Transposition in the occupation basis, including the reverse hop onto
an empty bridge. The basis is unnormalised on both sides of the form. -/

set_option autoImplicit false

namespace Kagome.Certificate.Local

theorem sum_add (xs : List Nat) (f g : Nat → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_swap (xs ys : List Nat) (f : Nat → Nat → Int) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons, List.sum_cons, Int.zero_add]; exact ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [sum_add ys (f x) (fun y => (xs.map (fun a => f a y)).sum)]

private theorem sum_perm {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap _ _ _ => exact Int.add_left_comm _ _ _
  | trans _ _ a b => exact a.trans b

private theorem change_mask (f g : Nat → Int) (σ : Nat → Nat)
    (hp : ((List.range 64).map σ).Perm (List.range 64))
    (he : ∀ m : Fin 64, f m = g (σ m)) :
    ((List.range 64).map f).sum = ((List.range 64).map g).sum := by
  have h := sum_perm (hp.map g)
  rw [List.map_map] at h
  rw [← h]
  exact congrArg List.sum (List.map_congr_left (fun m hm => he ⟨m,List.mem_range.mp hm⟩))

set_option maxHeartbeats 12000000 in
private theorem mask_permutations : ∀ i : Fin 6,
    ((List.range 64).map (fun m => exchanged m i)).Perm (List.range 64) ∧
    ((List.range 64).map (fun m => toggled m i)).Perm (List.range 64) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem exchange_inverse : ∀ (m : Fin 64) (s : Fin 6),
    exchanged (exchanged m s) s = m ∧
    (occupied (exchanged m s) s != occupied (exchanged m s) (nextSite s)) =
      (occupied m s != occupied m (nextSite s)) := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem toggle_inverse : ∀ (m : Fin 64) (i : Fin 6),
    toggled (toggled m i) i = m ∧ occupied (toggled m i) i = !occupied m i := by decide +kernel

theorem edge_symmetric (j k : Nat) (s : Fin 6) :
    ((List.range 64).map (fun m => edgeH j k m s)).sum =
    ((List.range 64).map (fun m => edgeH k j m s)).sum := by
  apply change_mask _ _ _ (mask_permutations s).1
  intro m
  obtain ⟨inv, occ⟩ := exchange_inverse m s
  simp only [edgeH, inv, occ, Int.mul_comm]

theorem site_transpose (j k : Nat) (i : Fin 6) :
    ((List.range 64).map (fun m => insertH j k m i)).sum =
    ((List.range 64).map (fun m => removeH k j m i)).sum := by
  apply change_mask _ _ _ (mask_permutations i).2
  intro m
  obtain ⟨inv, occ⟩ := toggle_inverse m i
  cases hm : occupied m i with
  | false =>
    have eq := (insert_rule m i hm).2.2.2
    simp [insertH, removeH, inv, occ, hm, eq, Int.mul_comm]
  | true => simp [insertH, removeH, occ, hm]

theorem cycle_symmetric (j k : Nat) :
    (matrixElement .cycle j k).h = (matrixElement .cycle k j).h ∧
    (matrixElement .cycle j k).p = (matrixElement .cycle k j).p := by
  simp only [matrixElement_eq, occupancy]
  unfold maskH maskP
  constructor
  · rw [sum_add, sum_add, sum_swap, sum_swap (List.range 64)]
    congr 1
    · simp only [Int.mul_comm (basis j _) (basis k _)]
    · apply congrArg List.sum
      apply List.map_congr_left
      intro s hs
      exact edge_symmetric j k ⟨s,List.mem_range.mp hs⟩
  · unfold edgeP
    simp only [Int.mul_comm (basis j _) (basis k _)]

theorem radial_symmetric (j k s : Nat) :
    (matrixElement (.radial s) j k).p = (matrixElement (.radial s) k j).p := by
  simp only [matrixElement_eq, occupancy]
  unfold maskP densityP
  simp only [Int.mul_comm (basis j _) (basis k _)]

/-- A direct overlap against the hopping operator in the reverse direction:
the ket carries a flip on the ring, the bra carries it on the bridge. -/
def reverseHop (s j k : Nat) : Int :=
  ((List.range 64).map (fun m => ((ends s).map (removeH j k m)).sum)).sum

/-- The transpose uses the same integer with the two ring labels exchanged.
No second tabulation or division by a bra norm is required. -/
theorem create_transpose (s : Fin 6) (j k : Nat) :
    (matrixElement (.create s) j k).h = reverseHop s k j := by
  simp only [matrixElement_eq, occupancy, reverseHop]
  unfold maskH
  rw [sum_swap, sum_swap (List.range 64)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact site_transpose j k ⟨i, ends_lt s.isLt hi⟩

end Kagome.Certificate.Local
