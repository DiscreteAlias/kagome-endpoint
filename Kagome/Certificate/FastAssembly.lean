import Kagome.Certificate.FastFormula
import Kagome.Certificate.RowFacts
/-! Admissible sizes for both certificates. The guard holds even with eight
bridges per row and both endpoints retained. -/
set_option autoImplicit false
namespace Kagome.Certificate.Fast

private theorem flat_le {α β : Type} (xs : List α) (f : α → List β)
    (n : Nat) (hf : ∀ x, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (hf x)

theorem code_bound (w : Nat) : (codes w).length ≤ 16 := by
  rw [codes,List.length_map,hits]
  apply Nat.le_trans (flat_le _ _ 2 ?_)
  · simp only [Replay.decode,Replay.tokens,List.toList_toArray]
    have h := List.length_filter_le (fun t : Token => t.label != 0) ((List.range 8).map (Replay.token w))
    rw [List.length_map,List.length_range] at h
    omega
  · intro t
    unfold emit
    split
    · simp
    · split <;> simp

theorem no_carry {t : Packed.Tree} {n : Nat} {D : Nat} {xs : List Nat}
    (v : Packed.Verified t n D) (h : n ≤ 600000)
    (perm : (t.rows.flatMap codes).Perm xs) : xs.length * xs.length < 2^48 := by
  have b := flat_le t.rows codes 16 code_bound
  rw [v.readback.1,perm.length_eq] at b
  have l : xs.length ≤ 9600000 := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul l l) (by decide)

theorem assemble {t : Packed.Tree} {n : Nat} {D : Nat} {ds : Exterior.Table}
    {xs : List Nat} {p : Nat} (matrices : Channels)
    (v : Packed.Verified t n D) (h : n ≤ 600000)
    (rows : Replay.RowFacts t Local.sparseTables)
    (perm : (t.rows.flatMap codes).Perm xs)
    (result : GoodSum (xs.length * xs.length) p (pairTotal contrib xs xs))
    (values : checked p ds = true) : Exterior.Formula t ds :=
  exact_formula matrices rows.valid perm (no_carry v h perm) result values

#print axioms assemble
end Kagome.Certificate.Fast
