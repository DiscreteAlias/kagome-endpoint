import Kagome.Certificate.Labels

/-!
Read the seven-bit labels of each decoded record as physical changes.
A zero label is padding. The changed rings have labels 1 through 63,
and the occupied bridges have labels 64 through 66. The charge and norm
identities refer to the decoded data, independently of the file parser.
-/

set_option autoImplicit false
namespace Kagome.Certificate.Packed

private theorem blockLegal (n p : Nat) :
    blockOK legal n p = true ↔ ∀ w ∈ blockWords n p, score w ≤ 5 := by
  induction n generalizing p with
  | zero => simp [blockOK, blockWords]
  | succ n ih =>
    simp only [blockOK, blockWords, Bool.and_eq_true, ih, List.forall_mem_cons]
    exact and_congr (by rw [legal, Nat.ble_eq]) Iff.rfl

private theorem fullLegal_iff (xs : List Nat) :
    fullLegal xs = true ↔ ∀ w ∈ decodeFull xs, score w ≤ 5 := by
  induction xs with
  | nil => simp [fullLegal, decodeFull]
  | cons x xs ih =>
    rw [show decodeFull (x :: xs) = blockWords 16 x ++ decodeFull xs from List.flatMap_cons]
    simp only [fullLegal, Bool.and_eq_true, ih, blockLegal, List.forall_mem_append]

theorem treeLegal (t : Tree) : t.legal = true ↔ ∀ w ∈ t.rows, score w ≤ 5 := by
  induction t with
  | leaf b =>
    simp only [Tree.legal, Tree.rows, Batch.rows, Bool.and_eq_true, fullLegal_iff,
      blockLegal, List.forall_mem_append]
  | append l r a b =>
    simp only [Tree.legal, Tree.rows, Bool.and_eq_true, a, b, List.forall_mem_append]

def labels (w : Nat) : List Nat := [0,1,2,3,4,5,6,7].map (label w)
def isPad (j : Nat) : Bool := decide (j = 0)
def isChanged (j : Nat) : Bool := decide (0 < j ∧ j < 64)
def isBridge (j : Nat) : Bool := decide (64 ≤ j ∧ j ≤ 66)
def pads (w : Nat) : List Nat := (labels w).filter isPad
def changed (w : Nat) : List Nat := (labels w).filter isChanged
def bridges (w : Nat) : List Nat := (labels w).filter isBridge

theorem mem_pads (j w : Nat) : j ∈ pads w ↔ j ∈ labels w ∧ j = 0 := by
  simp [pads, isPad]

theorem mem_changed (j w : Nat) : j ∈ changed w ↔ j ∈ labels w ∧ 0 < j ∧ j < 64 := by
  simp [changed, isChanged]

theorem mem_bridges (j w : Nat) : j ∈ bridges w ↔ j ∈ labels w ∧ 64 ≤ j ∧ j ≤ 66 := by
  simp [bridges, isBridge]

theorem labels_length (w : Nat) : (labels w).length = 8 := rfl

theorem label_lt (w i : Nat) : label w i < 128 := by
  change (Nat.shiftRight w (Nat.add 21 (Nat.mul 13 i)) &&& 127) < 128
  exact Nat.lt_succ_of_le Nat.and_le_right

private theorem labels_lt (w : Nat) : ∀ j ∈ labels w, j < 128 := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
  exact label_lt w i

private theorem score_sum (w : Nat) : score w = ((labels w).map tag).sum := by
  simp only [score, labels, Nat.add_eq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.add_assoc]

private theorem tags_valid {xs : List Nat} (range : ∀ j ∈ xs, j < 128)
    (low : (xs.map tag).sum ≤ 5) : ∀ j ∈ xs, j ≤ 66 := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.map_cons, List.sum_cons] at low
    rw [List.forall_mem_cons] at range ⊢
    refine ⟨?_, ih range.2 (by omega)⟩
    by_cases hj : j ≤ 66
    · exact hj
    · have h0 : j ≠ 0 := by omega
      have h64 : ¬ j < 64 := by omega
      have high : tag j = 8 := by
        simpa [hj, h0, h64] using tag_table ⟨j, range.1⟩
      omega

/-- The three packed lookup tables agree with the ring and bridge
interpretations. A padding slot contributes zero excess and a factor 6. -/
private theorem slot {j : Nat} (hj : j ≤ 66) :
    tag j = (if isChanged j then 1 else 0) ∧
    (wgt j : Int) = (if isChanged j then weight j else 6) ∧
    (occ j : Int) = 1 + (if isChanged j then (flips j : Int) - 1 else 0) +
      (if isBridge j then 1 else 0) := by
  have ht := tag_table ⟨j, by omega⟩
  have hw := weight_table ⟨j, by omega⟩
  have ho := charge_table ⟨j, by omega⟩
  by_cases h0 : j = 0
  · subst j
    decide +kernel
  have hp : 0 < j := by omega
  by_cases hr : j < 64
  · have hb : ¬ 64 ≤ j := by omega
    simp [hr, hp, hb, h0, isChanged, isBridge] at ht hw ho ⊢
    exact ⟨ht, hw, by omega⟩
  · have hb : 64 ≤ j := by omega
    simp [hr, hp, hb, h0, hj, isChanged, isBridge] at ht hw ho ⊢
    exact ⟨ht, hw, by omega⟩

private theorem count_changed {xs : List Nat} (ok : ∀ j ∈ xs, j ≤ 66) :
    (xs.map tag).sum = (xs.filter isChanged).length := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.forall_mem_cons] at ok
    rw [List.map_cons, List.sum_cons, ih ok.2, (slot ok.1).1, List.filter_cons]
    split <;> simp [Nat.add_comm]

theorem score_iff (w : Nat) : score w ≤ 5 ↔
    (∀ j ∈ labels w, j ≤ 66) ∧ (changed w).length ≤ 5 := by
  rw [score_sum]
  constructor
  · intro h
    have valid := tags_valid (labels_lt w) h
    exact ⟨valid, (count_changed valid) ▸ h⟩
  · rintro ⟨valid, h⟩
    rw [count_changed valid]
    exact h

private theorem partition_slots {xs : List Nat} (ok : ∀ j ∈ xs, j ≤ 66) :
    (xs.filter isPad).length + (xs.filter isChanged).length + (xs.filter isBridge).length =
      xs.length := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.forall_mem_cons] at ok
    have tail := ih ok.2
    by_cases hz : j = 0
    · subst j
      simp [isPad, isChanged, isBridge] at tail ⊢
      omega
    · have hp : 0 < j := by omega
      by_cases hr : j < 64
      · have hb : ¬ 64 ≤ j := by omega
        simp [isPad, isChanged, isBridge, hz, hp, hr, hb] at tail ⊢
        omega
      · have hb : 64 ≤ j := by omega
        simp [isPad, isChanged, isBridge, hz, hp, hr, hb, ok.1] at tail ⊢
        omega

theorem labels_partition {w : Nat} (hs : score w ≤ 5) :
    (pads w).length + (changed w).length + (bridges w).length = 8 :=
  (partition_slots ((score_iff w).mp hs).1).trans (labels_length w)

/-- Each changed ring contributes its population minus one. Each occupied
bridge adds one, and zero labels make no contribution. -/
def excess (w : Nat) : Int :=
  ((changed w).map (fun j => (flips j : Int) - 1)).sum + (bridges w).length

private theorem particles_sum (w : Nat) : particles w = ((labels w).map occ).sum := by
  simp only [particles, labels, Nat.add_eq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.add_assoc]

private theorem occ_expansion {xs : List Nat} (ok : ∀ j ∈ xs, j ≤ 66) :
    ((xs.map occ).sum : Int) = xs.length +
      (((xs.filter isChanged).map (fun j => (flips j : Int) - 1)).sum +
        ((xs.filter isBridge).length : Int)) := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.forall_mem_cons] at ok
    rw [List.map_cons, List.sum_cons, Int.natCast_add, (slot ok.1).2.2, ih ok.2]
    by_cases hr : isChanged j = true <;> by_cases hb : isBridge j = true <;>
      simp [hr, hb] <;> omega

theorem particles_eq {w : Nat} (hs : score w ≤ 5) :
    (particles w : Int) = 8 + excess w := by
  rw [particles_sum, occ_expansion ((score_iff w).mp hs).1, labels_length]
  rfl

theorem excess_one {w : Nat} (hs : score w ≤ 5) (hp : particles w = 9) :
    excess w = 1 := by
  have h := particles_eq hs
  rw [hp] at h
  omega

/-- Product of the six-site Gram diagonals for the indicated labels. -/
def weightProduct (xs : List Nat) : Int := xs.foldr (fun j p => weight j * p) 1

private def packedProduct (xs : List Nat) : Nat := xs.foldr (fun j p => wgt j * p) 1

private theorem mass_product (w : Nat) : mass w = packedProduct (labels w) / 36 := by
  unfold mass
  change Nat.div _ 36 = Nat.div _ 36
  congr 1
  simp only [packedProduct, labels, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, Nat.mul_eq, Nat.mul_assoc, Nat.mul_one]

private theorem product_expansion {xs : List Nat} (ok : ∀ j ∈ xs, j ≤ 66) :
    (packedProduct xs : Int) =
      6 ^ (xs.length - (xs.filter isChanged).length) * weightProduct (xs.filter isChanged) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.forall_mem_cons] at ok
    have next : packedProduct (j :: xs) = wgt j * packedProduct xs := rfl
    rw [next, Int.natCast_mul, (slot ok.1).2.1, ih ok.2, List.length_cons, List.filter_cons]
    split
    · rw [List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact Int.mul_left_comm _ _ _
    · rw [Nat.sub_add_comm (List.length_filter_le isChanged xs), Int.pow_succ]
      simp only [Int.mul_assoc, Int.mul_comm]

/-- The packed division by 36 removes exactly two unused factors of 6. -/
theorem mass_eq {w : Nat} (hs : score w ≤ 5) :
    (mass w : Int) = 6 ^ (6 - (changed w).length) * weightProduct (changed w) := by
  obtain ⟨valid, bound⟩ := (score_iff w).mp hs
  rw [mass_product, Int.natCast_ediv, product_expansion valid, labels_length]
  change ((6 : Int) ^ (8 - (changed w).length) * weightProduct (changed w)) / 36 = _
  have splitPower : 8 - (changed w).length = 2 + (6 - (changed w).length) := by omega
  rw [splitPower, Int.pow_add, Int.mul_assoc]
  change (36 * _) / 36 = _
  exact Int.mul_ediv_cancel_left _ (by decide)

/-- The integer contribution of a single record to the scaled norm. -/
def normTerm (w : Nat) : Int :=
  amplitude w * amplitude w *
    (6 ^ (6 - (changed w).length) * weightProduct (changed w))

theorem normTerm_formula {w : Nat} (hs : score w ≤ 5) :
    (dTerm w : Int) = normTerm w := by
  rw [normTerm_eq, mass_eq hs]
  rfl

private theorem norm_sum {xs : List Nat} (hs : ∀ w ∈ xs, score w ≤ 5) :
    (xs.map normTerm).sum = ((xs.map dTerm).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    rw [List.forall_mem_cons] at hs
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, normTerm_formula hs.1, ih hs.2]

/-- Discharge the label, excess and norm claims simultaneously for the
same decoded records already checked by the batch proofs. -/
theorem Verified.semantics {t : Tree} {n d : Nat} (h : Verified t n d) (hl : t.legal = true) :
    t.rows.length = n ∧
    (∀ w ∈ t.rows, (∀ j ∈ labels w, j ≤ 66) ∧ (changed w).length ≤ 5 ∧ excess w = 1) ∧
    (t.rows.map normTerm).sum = (d : Int) := by
  obtain ⟨count, charged, norm⟩ := h.readback
  have scores := (treeLegal t).mp hl
  refine ⟨count, ?_, ?_⟩
  · intro w hw
    have hs := scores w hw
    obtain ⟨valid, bound⟩ := (score_iff w).mp hs
    exact ⟨valid, bound, excess_one hs (charged w hw)⟩
  · rw [norm_sum scores, norm]

end Kagome.Certificate.Packed
