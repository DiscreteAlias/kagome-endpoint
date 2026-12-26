import Kagome.Certificate.LocalCycle

/-!
Occupation matrix of one three-site triangle. Inputs and outputs on the
two ring sites and the bridge are independent bits. All remaining bits
are fixed. The only off-diagonal entries of twice the local cost are unit
hops within the same population sector. The two diagonal coefficients
are n and n(n-1) for a triangle containing n flips.
-/

set_option autoImplicit false
namespace Kagome.Certificate.Local

def outputs (m s : Nat) : List Nat :=
  [m, toggled m s, toggled m (nextSite s), exchanged m s]

set_option maxHeartbeats 6000000 in
theorem outputs_valid : ∀ (m : Fin 64) (s : Fin 6),
    (outputs m s).Nodup ∧ ∀ n ∈ outputs m s, n < 64 := by decide +kernel

private theorem outputs_spectator {m s n : Nat} (hn : n ∈ outputs m s) :
    ∀ i ∉ ends s, occupied n i = occupied m i := by
  intro i hi
  have h := hi
  simp [ends] at h
  simp [outputs] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · rfl
  · exact (transfer_spectator m s i h.1).2
  · exact (transfer_spectator m (nextSite s) i h.2).2
  · exact exchange_spectator m s i hi

private theorem outputs_bits (m : Nat) (s : Fin 6) :
    occupied (toggled m s) s = !occupied m s ∧
    occupied (toggled m s) (nextSite s) = occupied m (nextSite s) ∧
    occupied (toggled m (nextSite s)) s = occupied m s ∧
    occupied (toggled m (nextSite s)) (nextSite s) = !occupied m (nextSite s) ∧
    occupied (exchanged m s) s = !occupied m s ∧
    occupied (exchanged m s) (nextSite s) = !occupied m (nextSite s) := by
  simp [occupied_testBit, exchanged, toggled, Nat.one_shiftLeft, ends_distinct s,
    Ne.symm (ends_distinct s)]

private theorem bool_complement {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem outputs_iff (m n : Nat) (s : Fin 6) :
    n ∈ outputs m s ↔ ∀ i ∉ ends s, occupied n i = occupied m i := by
  refine ⟨outputs_spectator, ?_⟩
  intro same
  have eq (x : Nat) (hx : x ∈ outputs m s)
      (a : occupied n s = occupied x s)
      (b : occupied n (nextSite s) = occupied x (nextSite s)) : n = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [← occupied_testBit, ← occupied_testBit]
    by_cases hi : i ∈ ends s
    · simp [ends] at hi
      rcases hi with rfl | rfl
      · exact a
      · exact b
    · rw [same i hi, outputs_spectator hx i hi]
  obtain ⟨v₁,v₂,w₁,w₂,d₁,d₂⟩ := outputs_bits m s
  by_cases left : occupied n s = occupied m s
  · by_cases right : occupied n (nextSite s) = occupied m (nextSite s)
    · rw [eq m (by simp [outputs]) left right]; simp [outputs]
    · have h := bool_complement right
      rw [eq (toggled m (nextSite s)) (by simp [outputs]) (left.trans w₁.symm) (h.trans w₂.symm)]
      simp [outputs]
  · have h := bool_complement left
    by_cases right : occupied n (nextSite s) = occupied m (nextSite s)
    · rw [eq (toggled m s) (by simp [outputs]) (h.trans v₁.symm) (right.trans v₂.symm)]
      simp [outputs]
    · have h' := bool_complement right
      rw [eq (exchanged m s) (by simp [outputs]) (h.trans d₁.symm) (h'.trans d₂.symm)]
      simp [outputs]

abbrev TriangleMatrix := Bool → Bool → Bool → Bool → Bool → Bool → Int

def count3 (a b c : Bool) : Nat := a.toNat + b.toNat + c.toNat

def kinetic : TriangleMatrix := fun a b c x y z =>
  if (a,b,c) = (x,y,z) then (count3 a b c : Int)
  else if count3 a b c = count3 x y z then 1 else 0

def density : TriangleMatrix := fun a b c x y z =>
  if (a,b,c) = (x,y,z) then
    (count3 a b c : Int) * ((count3 a b c : Int) - 1)
  else 0

/-- One fixed incoming mask, all four possible outgoing ring configurations
and specified incoming and outgoing bridge bits. -/
def onMask (f : TriangleMatrix) (s j k : Nat) (c z : Bool) (m : Nat) : Int :=
  ((outputs m s).map (fun n =>
    f (occupied m s) (occupied m (nextSite s)) c
      (occupied n s) (occupied n (nextSite s)) z * (basis j m * basis k n))).sum

def triangle (f : TriangleMatrix) (s j k : Nat) (c z : Bool) : Int :=
  ((List.range 64).map (onMask f s j k c z)).sum

private def four (f : TriangleMatrix) (a b c z : Bool) (u v w d : Int) : Int :=
  f a b c a b z * u + f a b c (!a) b z * v +
  f a b c a (!b) z * w + f a b c (!a) (!b) z * d

private theorem onMask_four (f : TriangleMatrix) (s : Fin 6) (j k : Nat) (c z : Bool) (m : Nat) :
    onMask f s j k c z m = four f (occupied m s) (occupied m (nextSite s)) c z
      (basis j m * basis k m) (basis j m * basis k (toggled m s))
      (basis j m * basis k (toggled m (nextSite s))) (basis j m * basis k (exchanged m s)) := by
  obtain ⟨v₁,v₂,w₁,w₂,d₁,d₂⟩ := outputs_bits m s
  simp only [onMask, four, outputs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    v₁,v₂,w₁,w₂,d₁,d₂, Int.add_zero, Int.add_assoc]

private theorem four_h (a b c z : Bool) (u v w d : Int) :
    four kinetic a b c z u v w d =
      if c = z then
        ((a.toNat : Int) + b.toNat + c.toNat) * u + (if a != b then d else 0)
      else (if a != c then v else 0) + (if b != c then w else 0) := by
  cases a <;> cases b <;> cases c <;> cases z <;> simp [four, kinetic, count3] <;> omega

private theorem four_p (a b c z : Bool) (u v w d : Int) :
    four density a b c z u v w d =
      if c = z then (if a && b then 2 * u else 0) +
        (if c then (if a then 2 * u else 0) + (if b then 2 * u else 0) else 0)
      else 0 := by
  cases a <;> cases b <;> cases c <;> cases z <;> simp [four, density, count3] <;> omega


/-- With no bridge flip, only the part belonging to the cycle remains. -/
theorem triangle_empty (s : Fin 6) (j k : Nat) :
    triangle kinetic s j k false false = ringSideH s j k ∧
    triangle density s j k false false = ringSideP s j k := by
  constructor <;> apply congrArg List.sum <;> apply List.map_congr_left <;> intro m _
  · rw [onMask_four, four_h]
    simp [sideH, ringCount, edgeH]
  · rw [onMask_four, four_p]
    simp [edgeP]

/-- An occupied bridge supplies one copy of its diagonal at each end
and the radial density at this side. The Gram factor is zero off diagonal. -/
theorem triangle_occupied (s : Fin 6) (j k : Nat) :
    triangle kinetic s j k true true = ringSideH s j k + gram j k ∧
    triangle density s j k true true =
      ringSideP s j k + (matrixElement (.radial s) j k).p := by
  rw [gram_sum, matrixElement_eq]
  simp only [triangle, ringSideH, ringSideP, occupancy]
  constructor <;> rw [← sum_add] <;> apply congrArg List.sum <;>
    apply List.map_congr_left <;> intro m _
  · rw [onMask_four, four_h]
    simp only [sideH, ringCount, edgeH, ↓reduceIte, Bool.toNat_true, Int.natCast_one,
      Int.add_mul, Int.one_mul]
    omega
  · rw [onMask_four, four_p]
    simp [edgeP, maskP, ends, densityP]

private theorem insert_toggle (j k : Nat) (m : Fin 64) (i : Fin 6) :
    insertH j k m i = if occupied m i then 0 else basis j m * basis k (toggled m i) := by
  unfold insertH
  split
  · rfl
  next h =>
    rw [(insert_rule m i (Bool.not_eq_true _ |>.mp h)).2.2.2]

private theorem density_off (s : Fin 6) (j k : Nat) (c z : Bool) (h : c ≠ z) :
    triangle density s j k c z = 0 := by
  have hz (m : Nat) : onMask density s j k c z m = 0 := by
    rw [onMask_four, four_p, if_neg h]
  unfold triangle
  generalize List.range 64 = xs
  induction xs with
  | nil => rfl
  | cons m xs ih => rw [List.map_cons, List.sum_cons, hz, ih, Int.add_zero]

/-- The true-to-false bridge block is exactly the creation row. -/
theorem triangle_create (s : Fin 6) (j k : Nat) :
    triangle kinetic s j k true false = (matrixElement (.create s) j k).h ∧
    triangle density s j k true false = 0 := by
  refine ⟨?_, density_off s j k _ _ (by decide)⟩
  rw [matrixElement_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  have bound := List.mem_range.mp hm
  have a := insert_toggle j k ⟨m,bound⟩ s
  have b := insert_toggle j k ⟨m,bound⟩ ⟨nextSite s,Nat.mod_lt _ (by decide)⟩
  rw [onMask_four, four_h]
  simp only [maskH, ends, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a, b]
  cases ha : occupied m s <;> cases hb : occupied m (nextSite s) <;> simp

/-- The false-to-true block is the same stored column with bra and ket
interchanged, justifying the equal contribution at opposite displacement. -/
theorem triangle_remove (s : Fin 6) (j k : Nat) :
    triangle kinetic s j k false true = (matrixElement (.create s) k j).h ∧
    triangle density s j k false true = 0 := by
  refine ⟨?_, density_off s j k _ _ (by decide)⟩
  rw [create_transpose]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  rw [onMask_four, four_h]
  simp [ends, removeH]

end Kagome.Certificate.Local
