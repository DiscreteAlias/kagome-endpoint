import Kagome.Certificate.Collection

/-! Semantic specification of packed traversal. Neither the count nor the
charge conclusion is a proposition about an external text parser. Both
quantify over the records decoded from the very same internal literals. -/
set_option autoImplicit false
namespace Kagome.Certificate.Packed

def blockWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, p => Nat.land p 42535295865117307932921825928971026431 ::
      blockWords n (Nat.shiftRight p 125)

def decodeFull (xs : List Nat) := xs.flatMap (blockWords 16)
def Batch.rows (b : Batch) := decodeFull b.words ++ blockWords b.leftover b.last
def Tree.rows : Tree → List Nat
  | .leaf b => b.rows
  | .append l r => l.rows ++ r.rows

theorem blockSize (n p : Nat) : (blockWords n p).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [blockWords, ih]

theorem blockNorm (n p : Nat) : blockSum dTerm n p =
    ((blockWords n p).map dTerm).sum := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [blockWords,blockSum,List.map_cons,List.sum_cons,ih]; rfl

theorem blockCharge (n p : Nat) :
    blockOK (fun w => Nat.beq (particles w) 9) n p = true ↔
      ∀ w ∈ blockWords n p, particles w = 9 := by
  induction n generalizing p with
  | zero => simp [blockOK,blockWords]
  | succ n ih =>
    simp only [blockWords,blockOK,Bool.and_eq_true,ih,List.forall_mem_cons]
    exact and_congr (by rw [Nat.beq_eq]) Iff.rfl

private theorem sumAppend (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem fullSpec (xs : List Nat) :
    (decodeFull xs).length = xs.length * 16 ∧
    sum xs = ((decodeFull xs).map dTerm).sum ∧
    (chargeOK xs = true ↔ ∀ w ∈ decodeFull xs, particles w = 9) := by
  induction xs with
  | nil => exact ⟨rfl,rfl,by simp [chargeOK,decodeFull]⟩
  | cons x xs ih =>
    rw [show decodeFull (x :: xs) = blockWords 16 x ++ decodeFull xs by
      simp [decodeFull]]
    simp only [List.length_append,blockSize,ih.1,List.length_cons,Nat.succ_mul,
      sum,blockNorm,ih.2.1,List.map_append,sumAppend,chargeOK,Bool.and_eq_true,
      blockCharge,ih.2.2,List.forall_mem_append]
    exact ⟨Nat.add_comm _ _,rfl,trivial⟩

theorem treeSpec (t : Tree) :
    t.rows.length = t.count ∧ t.D = (t.rows.map dTerm).sum ∧
    (t.charged = true ↔ ∀ w ∈ t.rows, particles w = 9) := by
  induction t with
  | leaf b =>
    have ih := fullSpec b.words
    simp only [Tree.rows, Tree.count, Tree.D, Tree.charged, Batch.rows, Batch.count, Batch.D,
      Batch.check,List.length_append,ih.1,blockSize,ih.2.1,blockNorm,List.map_append,
      sumAppend,Bool.and_eq_true,ih.2.2,blockCharge,List.forall_mem_append]
    exact ⟨trivial,rfl,trivial⟩
  | append l r a b =>
    simp only [Tree.rows,Tree.count,Tree.D,Tree.charged,List.length_append,
      a.1,b.1,a.2.1,b.2.1,List.map_append,sumAppend,Bool.and_eq_true,
      a.2.2,b.2.2,List.forall_mem_append]
    exact ⟨trivial,trivial,trivial⟩

theorem Verified.readback {t : Tree} {n d : Nat} (h : Verified t n d) :
    t.rows.length = n ∧ (∀ w ∈ t.rows, particles w = 9) ∧
    (t.rows.map dTerm).sum = d :=
  ⟨(treeSpec t).1.trans h.count,(treeSpec t).2.2.mp h.charge,
    (treeSpec t).2.1.symm.trans h.norm⟩

end Kagome.Certificate.Packed
