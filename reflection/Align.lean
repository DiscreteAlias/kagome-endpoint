import Switch
import Kagome.Certificate.Readback

/-! Batchable exact comparison between a stream of emitted codes and the
nonzero lanes of the permutation network input. Each full input word
contains sixteen 125-bit rows. Only the last word can be short. -/
set_option autoImplicit false
namespace Kagome.Certificate.Fast
open Packed

def sameCodes : List Nat → List Nat → Bool
  | [], [] => true
  | a::as, b::bs => Nat.beq a b && sameCodes as bs
  | _, _ => false

theorem sameCodes_eq {xs ys : List Nat} (h : sameCodes xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [sameCodes] at *
  | cons x xs ih =>
    cases ys with
    | nil => simp [sameCodes] at h
    | cons y ys =>
      simp only [sameCodes, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, ih h.2]

variable {w n last leftover : Nat} {f : Nat → List Nat} {ws xs ys src dst : List Nat}

def emitted (w n : Nat) (src : List Nat) :=
  (decodeBlocks w n src).filter (· != 0)

theorem emitted_append : emitted w n (src ++ dst) = emitted w n src ++ emitted w n dst := by
  simp [emitted, decodeBlocks, List.flatMap_append]

def Aligned (w n : Nat) (f : Nat → List Nat) (ws : List Nat)
    (leftover last : Nat) (src : List Nat) : Prop :=
  (decodeFull ws ++ blockWords leftover last).flatMap f = emitted w n src

theorem aligned (w n : Nat) (f : Nat → List Nat) (ws : List Nat)
    (leftover last : Nat) (src : List Nat)
    (h : sameCodes ((decodeFull ws ++ blockWords leftover last).flatMap f)
                   (emitted w n src) = true) : Aligned w n f ws leftover last src :=
  sameCodes_eq h

theorem Aligned.join (l : Aligned w n f xs 0 0 src)
    (r : Aligned w n f ys leftover last dst) :
    Aligned w n f (xs ++ ys) leftover last (src ++ dst) := by
  simp only [Aligned,decodeFull,List.flatMap_append,List.append_assoc,
    blockWords,List.append_nil] at l r ⊢
  rw [emitted_append, ← l, ← r]

def Linked (w n : Nat) (f : Nat → List Nat) (t : Tree) (src : List Nat) : Prop :=
  t.rows.flatMap f = emitted w n src

theorem Aligned.link (t : Tree) (a : Aligned w n f ws leftover last src)
    (h : t = .leaf ⟨ws,last,leftover⟩) : Linked w n f t src := by
  rw [h]
  exact a

theorem Linked.join {l r : Tree} (a : Linked w n f l src) (b : Linked w n f r dst) :
    Linked w n f (.append l r) (src ++ dst) := by
  rw [Linked, Tree.rows, List.flatMap_append, emitted_append, a, b]

theorem emitted_zero (w n k : Nat) : emitted w n (List.replicate k 0) = [] := by
  have z : emitted w n [0] = [] := by
    induction n with
    | zero => simp [emitted,decodeBlocks,unpack]
    | succ n ih => simpa [emitted,decodeBlocks,unpack] using ih
  induction k with
  | zero => simp [emitted,decodeBlocks]
  | succ k ih =>
    rw [List.replicate_succ, ← List.singleton_append, emitted_append,z,ih]
    rfl

theorem Linked.finish {t : Tree} (h : Linked w n f t src) (k : Nat) :
    t.rows.flatMap f = (decodeBlocks w n (src ++ List.replicate k 0)).filter (· != 0) := by
  change _ = emitted w n _
  rw [emitted_append, emitted_zero, List.append_nil]
  exact h

end Kagome.Certificate.Fast
