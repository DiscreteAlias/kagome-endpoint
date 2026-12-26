import Kagome.Certificate.Diagonal
import Kagome.Certificate.Semantics

/-!
Recover the two integer columns separately. For a changed ring the
density counts the occupied neighbouring pairs, including sites 5 and 0.
The one-flip combinations have no such pairs. -/
namespace Kagome.Certificate.Packed

def pairCount (j : Nat) : Nat :=
  ((List.range 6).map (fun i =>
    ((j >>> i) &&& 1) * ((j >>> ((i+1)%6)) &&& 1))).sum

set_option maxHeartbeats 3000000 in
theorem slots : ∀ j : Fin 67, slotValue j.val =
    (if isBridge j.val then 1 else 0) +
    base * (if isChanged j.val then pairCount j.val else 0) := by decide +kernel

theorem slot_expansion {xs : List Nat} (h : ∀ j ∈ xs, j ≤ 66) :
    (xs.map slotValue).sum =
    (xs.filter isBridge).length + base * ((xs.filter isChanged).map pairCount).sum := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.forall_mem_cons] at h
    have t := slots ⟨j,by omega⟩
    simp only at t
    rw [List.map_cons,List.sum_cons,t,ih h.2,List.filter_cons,List.filter_cons]
    cases hb : isBridge j <;> cases hc : isChanged j <;>
      simp [Nat.mul_add] <;> omega

def pairs (w : Nat) := ((changed w).map pairCount).sum
def bridgeTerm (w : Nat) := 2 * dTerm w * (bridges w).length
def ringTerm (w : Nat) := 2 * dTerm w * pairs w

theorem diagonal_expansion {w : Nat} (hs : score w ≤ 5) :
    diagTerm w = bridgeTerm w + base * ringTerm w := by
  have e : diagonal w = ((labels w).map slotValue).sum := by
    simp only [diagonal, labels, Nat.add_eq,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,Nat.add_assoc]
  rw [diagTerm,e,slot_expansion ((score_iff w).mp hs).1]
  change 2 * dTerm w * ((bridges w).length + base * pairs w) = _
  rw [Nat.mul_add,Nat.mul_left_comm (2*dTerm w) base]
  rfl

theorem low_bound (xs : List Nat) : (xs.map bridgeTerm).sum ≤ 16 * (xs.map dTerm).sum := by
  induction xs with
  | nil => simp
  | cons w xs ih =>
    have b : (bridges w).length ≤ 8 := Nat.le_trans (List.length_filter_le isBridge (labels w))
      (Nat.le_of_eq (labels_length w))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    apply Nat.add_le_add _ ih
    refine Nat.le_trans (Nat.mul_le_mul_left (2*dTerm w) b) ?_
    rw [Nat.mul_comm _ 8, ← Nat.mul_assoc]
    exact Nat.le_refl _

theorem split_sum (xs : List Nat) (hs : ∀ w ∈ xs, score w ≤ 5) :
    (xs.map diagTerm).sum = (xs.map bridgeTerm).sum + base * (xs.map ringTerm).sum := by
  induction xs with
  | nil => simp
  | cons w xs ih =>
    rw [List.forall_mem_cons] at hs
    simp only [List.map_cons,List.sum_cons,diagonal_expansion hs.1,ih hs.2,Nat.mul_add]
    omega

private theorem sum_app (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

private theorem block_diag (n p : Nat) : blockSum diagTerm n p =
    ((blockWords n p).map diagTerm).sum := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [blockWords,blockSum,List.map_cons,List.sum_cons,ih]; rfl

private theorem full_diag (xs : List Nat) :
    fullDiag xs = ((decodeFull xs).map diagTerm).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show decodeFull (x :: xs) = blockWords 16 x ++ decodeFull xs by simp [decodeFull]]
    rw [fullDiag,block_diag,ih,List.map_append,sum_app]
    rfl

theorem tree_diag (t : Tree) : t.diag = (t.rows.map diagTerm).sum := by
  induction t with
  | leaf b =>
    rw [Tree.diag,Tree.rows,Batch.rows,List.map_append,sum_app,full_diag,block_diag]
    rfl
  | append a b ha hb =>
    rw [Tree.diag,Tree.rows,List.map_append,sum_app,ha,hb]
    rfl

theorem Verified.columns {t : Tree} {n d low high : Nat} (v : Verified t n d)
    (ok : t.legal = true) (small : 16*d < base) (lt : low < base)
    (eq : t.diag = low + base * high) :
    (t.rows.map bridgeTerm).sum = low ∧ (t.rows.map ringTerm).sum = high := by
  rw [tree_diag,split_sum t.rows ((treeLegal t).mp ok)] at eq
  have bound := low_bound t.rows
  rw [v.readback.2.2] at bound
  unfold base at *
  omega

end Kagome.Certificate.Packed

