import Kagome.Certificate.DiagonalSpec
import Kagome.Certificate.Gram

/-! The internal density operator is diagonal even on the six modes
that are superpositions. Its value on a ring counts all six cyclic pairs. -/
namespace Kagome.Certificate.Packed

set_option maxHeartbeats 100000000 in
theorem pair_on_support : ∀ j m : Fin 64, basis j.val m.val ≠ 0 →
    pairCount m.val = pairCount j.val := by decide +kernel

theorem pair_scalar (j : Fin 64) (m : Fin 64) :
    (pairCount m.val : Int) * basis j.val m.val =
      (pairCount j.val : Int) * basis j.val m.val := by
  by_cases h : basis j.val m.val = 0
  · simp [h]
  rw [pair_on_support j m h]

def pairForm (j k : Nat) :=
  (List.range 64).foldl (fun acc m =>
    acc + 2 * (pairCount m : Int) * basis j m * basis k m) (0 : Int)

private theorem evaluate (j k : Fin 64) (xs : List Nat) (h : ∀ m ∈ xs, m < 64) (a : Int) :
    xs.foldl (fun acc m => acc + 2 * (pairCount m : Int) * basis j m * basis k m)
      (2 * (pairCount j : Int) * a) =
    2 * (pairCount j : Int) * xs.foldl (fun acc m => acc + basis j m * basis k m) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons m xs ih =>
    rw [List.forall_mem_cons] at h
    have z : (pairCount m : Int) * basis j m = (pairCount j : Int) * basis j m :=
      pair_scalar j ⟨m,h.1⟩
    rw [List.foldl_cons,List.foldl_cons,← ih h.2 (a+basis j m*basis k m)]
    rw [Int.mul_add]
    simp only [Int.mul_assoc]
    rw [← Int.mul_assoc (pairCount m : Int), z, Int.mul_assoc]

theorem pair_matrix (j k : Fin 64) :
    pairForm j k = if j = k then 2 * (pairCount j : Int) * ringNorm j else 0 := by
  have v := evaluate j k (List.range 64) (fun _ h => List.mem_range.mp h) 0
  rw [Int.mul_zero] at v
  change pairForm j k = 2 * (pairCount j : Int) * gram j k at v
  rw [v,gram_table]
  split <;> simp

end Kagome.Certificate.Packed
