import Kagome.Certificate.Readback

/-!
The slot order uses four ranks per location, one for the ring and one
for each of the three possible bridges. At a nonempty slot, the next
rank must be strictly greater. Padding has rank 180 and can repeat,
provided that its location field is also zero.
-/
set_option autoImplicit false

namespace Kagome.Certificate.Packed

def rank (w i : Nat) := Nat.add (Nat.mul 4 (location w i)) (Nat.sub (label w i) 63)
def lower (w i : Nat) :=
  bif Nat.beq (label w i) 0 then Nat.add 180 (location w i) else rank w i
def upper (w i : Nat) :=
  bif Nat.beq (label w i) 0 then Nat.add 180 (location w i) else Nat.add (rank w i) 1

def shape (w : Nat) : Bool :=
  Nat.ble 1 (mag w) && (Nat.ble (mag w) 1000000 &&
  (Nat.ble 1 (label w 0) && (Nat.beq (location w 0) 4 &&
  (Nat.ble (upper w 0) (lower w 1) &&
  (Nat.ble (upper w 1) (lower w 2) &&
  (Nat.ble (upper w 2) (lower w 3) &&
  (Nat.ble (upper w 3) (lower w 4) &&
  (Nat.ble (upper w 4) (lower w 5) &&
  (Nat.ble (upper w 5) (lower w 6) &&
  (Nat.ble (upper w 6) (lower w 7) &&
  Nat.ble (upper w 7) 180))))))))))

def fullShape : List Nat → Bool
  | [] => true
  | p::ps => blockOK shape 16 p && fullShape ps

def Tree.shaped : Tree → Bool
  | .leaf b => fullShape b.words && blockOK shape b.leftover b.last
  | .append a b => a.shaped && b.shaped

theorem shape_join {a b : Tree} (ha : a.shaped = true) (hb : b.shaped = true) :
    (Tree.append a b).shaped = true :=
  (Bool.and_eq_true _ _).mpr ⟨ha, hb⟩

private theorem block_shape (n p : Nat) :
    blockOK shape n p = true ↔ ∀ w ∈ blockWords n p, shape w = true := by
  induction n generalizing p with
  | zero => simp [blockOK, blockWords]
  | succ n ih =>
    simp only [blockOK, blockWords, Bool.and_eq_true, ih, List.forall_mem_cons]

private theorem full_shape (xs : List Nat) :
    fullShape xs = true ↔ ∀ w ∈ decodeFull xs, shape w = true := by
  induction xs with
  | nil => simp [fullShape, decodeFull]
  | cons p ps ih =>
    rw [show decodeFull (p :: ps) = blockWords 16 p ++ decodeFull ps from List.flatMap_cons]
    simp only [fullShape, Bool.and_eq_true, ih, block_shape, List.forall_mem_append]

theorem treeShape (t : Tree) : t.shaped = true ↔ ∀ w ∈ t.rows, shape w = true := by
  induction t with
  | leaf b =>
    simp only [Tree.shaped, Tree.rows, Batch.rows, Bool.and_eq_true, full_shape,
      block_shape, List.forall_mem_append]
  | append a b ha hb =>
    simp only [Tree.shaped, Tree.rows, Bool.and_eq_true, ha, hb, List.forall_mem_append]

private def OrderedFrom (w : Nat) : Nat → List Nat → Prop
  | lo, [] => lo ≤ 180
  | lo, i::is => lo ≤ lower w i ∧ OrderedFrom w (upper w i) is

private theorem ranks {w lo : Nat} {is : List Nat} (ok : OrderedFrom w lo is) :
    lo ≤ 180 ∧
    (∀ i ∈ is, lo ≤ lower w i ∧ upper w i ≤ 180) ∧
    is.Pairwise (fun i j => upper w i ≤ lower w j) := by
  induction is generalizing lo with
  | nil => exact ⟨ok, by simp⟩
  | cons i is ih =>
    rw [OrderedFrom] at ok
    have le : lower w i ≤ upper w i := by
      simp only [lower, upper, Bool.cond_eq_ite, Nat.add_eq]
      split <;> omega
    obtain ⟨lim, tail, pairs⟩ := ih ok.2
    rw [List.pairwise_cons, List.forall_mem_cons]
    exact ⟨Nat.le_trans ok.1 (Nat.le_trans le lim), ⟨⟨ok.1, lim⟩,
      fun j hj => ⟨Nat.le_trans ok.1 (Nat.le_trans le (tail j hj).1), (tail j hj).2⟩⟩,
      fun j hj => (tail j hj).1, pairs⟩

theorem shape_spec {w : Nat} (h : shape w = true) :
    1 ≤ mag w ∧ mag w ≤ 1000000 ∧ 1 ≤ label w 0 ∧ location w 0 = 4 ∧
    (∀ i < 8, upper w i ≤ 180) ∧
    (∀ i j, i < j → j < 8 → upper w i ≤ lower w j) := by
  simp only [shape, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨a,b,c,d,e⟩ := h
  have ok : OrderedFrom w 0 (List.range 8) := by
    change OrderedFrom w 0 [0,1,2,3,4,5,6,7]
    simp only [OrderedFrom]
    exact ⟨Nat.zero_le _, e⟩
  obtain ⟨_,lim,ord⟩ := ranks ok
  refine ⟨a,b,c,d,fun i hi => (lim i (List.mem_range.mpr hi)).2,?_⟩
  intro i j lt hj
  have p := List.pairwise_iff_getElem.mp ord i j (by simp; omega) (by simp; omega) lt
  simpa only [List.getElem_range] using p

theorem shape_padding {w : Nat} (h : shape w = true) :
    ∀ i j, i ≤ j → j < 8 → label w i = 0 → label w j = 0 ∧ location w j = 0 := by
  intro i j hij hj hi
  obtain ⟨_,_,_,_,lim,ord⟩ := shape_spec h
  have cap := lim j hj
  simp only [upper, Bool.cond_eq_ite, Nat.beq_eq, Nat.add_eq] at cap
  rcases Nat.eq_or_lt_of_le hij with he|lt
  · subst i
    rw [if_pos hi] at cap
    exact ⟨hi,by omega⟩
  have p := ord i j lt hj
  simp only [lower, upper, Bool.cond_eq_ite, Nat.beq_eq, Nat.add_eq, if_pos hi] at p
  split at cap <;> split at p <;> omega

end Kagome.Certificate.Packed
