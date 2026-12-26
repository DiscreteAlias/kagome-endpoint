import Kagome.Certificate.LocalSymmetry
import Kagome.Certificate.DensityGram

/-! A cycle is the sum of the ring parts of its six triangles. The two
diagonal site counts on every side add up to twice the ring population.
The internal density agrees with the count used by the packed checker. -/

set_option autoImplicit false

namespace Kagome.Certificate.Local

def ringCount (m s : Nat) : Int :=
  ((occupied m s).toNat : Int) + ((occupied m (nextSite s)).toNat : Int)

def doublePair (m s : Nat) : Int :=
  if occupied m s && occupied m (nextSite s) then 2 else 0

def sideH (j k m s : Nat) : Int :=
  ringCount m s * (basis j m * basis k m) + edgeH j k m s

def ringSideH (s j k : Nat) : Int :=
  ((List.range 64).map (fun m => sideH j k m s)).sum

def ringSideP (s j k : Nat) : Int :=
  ((List.range 64).map (fun m => edgeP j k m s)).sum

set_option maxHeartbeats 4000000 in
theorem diagonal_counts : ∀ m : Fin 64,
    ((List.range 6).map (ringCount m)).sum = 2 * (pop6 m : Int) ∧
    ((List.range 6).map (doublePair m)).sum = 2 * (Packed.pairCount m : Int) := by
  decide +kernel

private theorem sum_mul (xs : List Nat) (f : Nat → Int) (v : Int) :
    (xs.map (fun s => f s * v)).sum = (xs.map f).sum * v := by
  induction xs with
  | nil => simp
  | cons s xs ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons,
      List.sum_cons, Int.add_mul]

theorem maskH_sides (j k : Nat) (m : Fin 64) :
    maskH .cycle j k m = ((List.range 6).map (sideH j k m)).sum := by
  unfold sideH maskH
  rw [sum_add, sum_mul, (diagonal_counts m).1]

theorem cycle_sides (j k : Nat) :
    (matrixElement .cycle j k).h =
      ((List.range 6).map (fun s => ringSideH s j k)).sum ∧
    (matrixElement .cycle j k).p =
      ((List.range 6).map (fun s => ringSideP s j k)).sum := by
  simp only [matrixElement_eq, occupancy, ringSideH, ringSideP]
  constructor
  · rw [← sum_swap (List.range 64) (List.range 6) (sideH j k)]
    exact congrArg List.sum (List.map_congr_left (fun m hm =>
      maskH_sides j k ⟨m,List.mem_range.mp hm⟩))
  · exact sum_swap (List.range 64) (List.range 6) (edgeP j k)

theorem maskP_count (j k : Nat) (m : Fin 64) :
    maskP .cycle j k m = 2 * (Packed.pairCount m : Int) * basis j m * basis k m := by
  have aux : edgeP j k m = fun s => doublePair m s * (basis j m * basis k m) := by
    funext s
    unfold edgeP doublePair
    split <;> simp
  rw [maskP, aux, sum_mul, (diagonal_counts m).2, Int.mul_assoc _ (basis j m)]

theorem fold_sum (xs : List Nat) (f : Nat → Int) (a : Int) :
    xs.foldl (fun acc x => acc + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Int.add_assoc]

theorem gram_sum (j k : Nat) :
    gram j k = ((List.range 64).map (fun m => basis j m * basis k m)).sum := by
  rw [gram, fold_sum, Int.zero_add]

theorem cycle_pairForm (j k : Nat) :
    (matrixElement .cycle j k).p = Packed.pairForm j k := by
  rw [matrixElement_eq, Packed.pairForm, fold_sum, Int.zero_add]
  exact congrArg List.sum (List.map_congr_left (fun m hm =>
    maskP_count j k ⟨m,List.mem_range.mp hm⟩))

theorem cycle_density (j k : Fin 64) :
    (matrixElement .cycle j k).p =
      if j = k then 2 * (Packed.pairCount j : Int) * ringNorm j else 0 := by
  rw [cycle_pairForm, Packed.pair_matrix]

end Kagome.Certificate.Local
