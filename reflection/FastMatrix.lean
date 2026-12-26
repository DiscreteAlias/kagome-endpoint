import FastMatrixData
import Kagome.Certificate.Exterior

/-!
A byte table for the three local matrix elements. Its generator is untrusted.
The kernel checks all 13 × 64 × 64 bytes. The proof skips zero coefficients
in the incoming basis vector and applies the exact charge selection rule.
-/
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

namespace Kagome.Certificate.Fast
open Local

private def masks (j : Nat) : List Nat :=
  if j = 8 ∨ j = 32 then [2,4,16,32] else
  if flips j = 1 then [1,2,4,8,16,32] else
  if j = 1 then [0] else [j]

private theorem support : ∀ j : Fin 64,
    (List.range 64).filter (fun m => basis j m != 0) = masks j := by
  decide +kernel

private theorem skip (xs : List Nat) (f : Nat → Int)
    (hz : ∀ i, f i = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.sum_cons, hz, ih, Int.add_zero]

private theorem reduceList (j : Fin 64) (f : Nat → Int)
    (hz : ∀ m, basis j m = 0 → f m = 0) :
    ((List.range 64).map f).sum = ((masks j).map f).sum := by
  rw [← support]
  generalize List.range 64 = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : basis j x = 0
    · simp [h,hz x h,ih]
    · simp [h,ih]

private def sparse (op : Bond) (j k : Nat) : Int :=
  if flips k = flips j + flipChange op then
    match op with
    | .cycle | .create _ => ((masks j).map (maskH op j k)).sum
    | .radial _ => ((masks j).map (maskP op j k)).sum
  else 0

private theorem sparse_eq (op : Bond) (h : valid op) (j k : Fin 64) :
    sparse op j k = Exterior.localValue op j k := by
  unfold sparse Exterior.localValue
  split
  · cases op with
    | cycle =>
      symm
      apply reduceList
      intro m hz
      simp only [maskH,hz,Int.zero_mul,Int.mul_zero,Int.zero_add]
      exact skip _ _ (fun i => by simp [edgeH,hz])
    | create s =>
      symm
      exact reduceList j _ (fun m hz => skip _ _ (fun i => by simp [insertH,hz]))
    | radial s =>
      symm
      exact reduceList j _ (fun m hz => skip _ _ (fun i => by simp [densityP,hz]))
  · rename_i hn
    rw [← matrixElement_eq,charge_selection op h _ _ hn]
    cases op <;> rfl

private def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

private theorem every_spec {f : Nat → Bool} {n : Nat} (h : every f n = true)
    (i : Fin n) : f i.val = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases e : i.val = n
    · rw [e]; exact h.1
    · exact ih h.2 ⟨i.val, by omega⟩

/-- Four bits per ring label, least significant first. -/
private def encodedFlips (j : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x6554544354434332544343324332322154434332433232214332322132212101 (Nat.mul 4 j)) 15

private theorem flips_lookup : ∀ j : Fin 64, encodedFlips j = flips j := by
  decide +kernel

/-- Compare byte entries directly with the encoding of zero in all
charge-forbidden cases. -/
private def check (c : Nat) (op : Bond) : Bool :=
  every (fun j => every (fun k =>
    if Nat.beq (encodedFlips k) (Nat.add (encodedFlips j) (flipChange op))
    then decide ((mat c j k : Int) - 128 = sparse op j k)
    else Nat.beq (mat c j k) 128) 64) 64

private theorem check_sound {c : Nat} {op : Bond} (h : check c op = true)
    (j k : Fin 64) : (mat c j k : Int) - 128 = sparse op j k := by
  unfold check at h
  have t := every_spec (every_spec h j) k
  simp only [flips_lookup] at t
  split at t
  · exact of_decide_eq_true t
  · rename_i hn
    have ne : flips k ≠ flips j + flipChange op := by
      intro he
      apply hn
      rw [Nat.add_eq, he]; exact Nat.beq_refl _
    rw [Nat.eq_of_beq_eq_true t]
    unfold sparse
    rw [if_neg ne]
    rfl

private theorem proof0 : check 0 .cycle = true := by decide +kernel

private theorem proof1 : check 1 (.create 0) = true := by decide +kernel

private theorem proof2 : check 2 (.create 1) = true := by decide +kernel

private theorem proof3 : check 3 (.create 2) = true := by decide +kernel

private theorem proof4 : check 4 (.create 3) = true := by decide +kernel

private theorem proof5 : check 5 (.create 4) = true := by decide +kernel

private theorem proof6 : check 6 (.create 5) = true := by decide +kernel

private theorem proof7 : check 7 (.radial 0) = true := by decide +kernel

private theorem proof8 : check 8 (.radial 1) = true := by decide +kernel

private theorem proof9 : check 9 (.radial 2) = true := by decide +kernel

private theorem proof10 : check 10 (.radial 3) = true := by decide +kernel

private theorem proof11 : check 11 (.radial 4) = true := by decide +kernel

private theorem proof12 : check 12 (.radial 5) = true := by decide +kernel

theorem mat_cycle (j k : Fin 64) :
    (mat 0 j k : Int) - 128 = Exterior.localValue .cycle j k :=
  (check_sound proof0 j k).trans (sparse_eq .cycle trivial j k)

private theorem six (s : Fin 6) :
    s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by
  revert s
  decide +kernel

theorem mat_create (s : Fin 6) (j k : Fin 64) :
    (mat (1 + s.val) j k : Int) - 128 = Exterior.localValue (.create s.val) j k := by
  rw [← sparse_eq (.create s.val) s.isLt]
  rcases six s with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_sound proof1 j k
  · exact check_sound proof2 j k
  · exact check_sound proof3 j k
  · exact check_sound proof4 j k
  · exact check_sound proof5 j k
  · exact check_sound proof6 j k

theorem mat_radial (s : Fin 6) (j k : Fin 64) :
    (mat (7 + s.val) j k : Int) - 128 = Exterior.localValue (.radial s.val) j k := by
  rw [← sparse_eq (.radial s.val) s.isLt]
  rcases six s with rfl|rfl|rfl|rfl|rfl|rfl
  · exact check_sound proof7 j k
  · exact check_sound proof8 j k
  · exact check_sound proof9 j k
  · exact check_sound proof10 j k
  · exact check_sound proof11 j k
  · exact check_sound proof12 j k

#print axioms mat_cycle
#print axioms mat_create
#print axioms mat_radial

end Kagome.Certificate.Fast
