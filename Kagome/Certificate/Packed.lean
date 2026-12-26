import Kagome.Certificate.Basis

/-!
Every word retains all tokens and signs, including the distinction between a bridge and
a ring at the same point. A slot is 13 bits = 7 label bits + 6 location bits,
where location = 9*x + (y + 4). Zero slots pad to eight. The low 20 bits of
the word hold the magnitude and bit 20 holds the sign. The data generators
only create terms. All equations on those terms are checked in the kernel.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Packed

def label (w i : Nat) := Nat.land (Nat.shiftRight w (Nat.add 21 (Nat.mul 13 i))) 127
def location (w i : Nat) := Nat.land (Nat.shiftRight w (Nat.add 28 (Nat.mul 13 i))) 63
def mag (w : Nat) := Nat.land w 1048575
def amplitude (w : Nat) : Int :=
  if Nat.land w 1048576 = 0 then (mag w : Int) else -(mag w : Int)
def nibble (table j : Nat) := Nat.land (Nat.shiftRight table (Nat.mul 4 j)) 15

/-- One weight per slot. A bridge or padding slot contributes 6, since it
does not replace any background ring. Thus two of the eight factors of 6
are removed to get the reference scaling by 6^6. -/
def wgt : Nat → Nat := nibble
  5363123171977038839829609999282338450991746328236957351089424577488705612029380193357670613868286847414343180638644351193713769085489401821911274221213206

/-- One plus the excess. A bridge contributes 2, an unchanged ring 1. -/
def occ : Nat → Nat := nibble
  1787707723992346279943203333094112816997248776078985783696474859162901870676503323889440499012162086744413192746135155521607494000831126293297920915611905

set_option maxHeartbeats 10000000 in
theorem weight_table : ∀ j : Fin 67, (wgt j.val : Int) =
    if j.val < 64 then weight j.val else 6 := by decide +kernel

theorem charge_table : ∀ j : Fin 67, occ j.val =
    if j.val < 64 then flips j.val else 2 := by decide +kernel

/-- The energy contraction uses c² times this factor. -/
def mass (w : Nat) : Nat := Nat.div
  (Nat.mul
    (Nat.mul (Nat.mul (wgt (label w 0)) (wgt (label w 1)))
             (Nat.mul (wgt (label w 2)) (wgt (label w 3))))
    (Nat.mul (Nat.mul (wgt (label w 4)) (wgt (label w 5)))
             (Nat.mul (wgt (label w 6)) (wgt (label w 7))))) 36

def particles (w : Nat) : Nat :=
  Nat.add
    (Nat.add (Nat.add (occ (label w 0)) (occ (label w 1)))
             (Nat.add (occ (label w 2)) (occ (label w 3))))
    (Nat.add (Nat.add (occ (label w 4)) (occ (label w 5)))
             (Nat.add (occ (label w 6)) (occ (label w 7))))

def dTerm (w : Nat) := Nat.mul (Nat.mul (mag w) (mag w)) (mass w)

theorem normTerm_eq (w : Nat) :
    (dTerm w : Int) = amplitude w * amplitude w * mass w := by
  change ((mag w * mag w * mass w : Nat) : Int) = _
  unfold amplitude
  split <;> simp [Int.neg_mul_neg]

/-- Blocks of 16 records, low word first. Final block may be shorter. -/
def blockSum (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, p => Nat.add (f (Nat.land p 42535295865117307932921825928971026431))
     (blockSum f n (Nat.shiftRight p 125))
def blockOK (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, p => f (Nat.land p 42535295865117307932921825928971026431) &&
     blockOK f n (Nat.shiftRight p 125)

def sum : List Nat → Nat
  | [] => 0
  | p::ps => Nat.add (blockSum dTerm 16 p) (sum ps)

def chargeOK : List Nat → Bool
  | [] => true
  | p::ps => blockOK (fun w => Nat.beq (particles w) 9) 16 p && chargeOK ps

structure Batch where
  words : List Nat
  last : Nat
  leftover : Nat

def Batch.D (b : Batch) := Nat.add (sum b.words) (blockSum dTerm b.leftover b.last)
def Batch.check (b : Batch) :=
  chargeOK b.words && blockOK (fun w => Nat.beq (particles w) 9) b.leftover b.last
def Batch.count (b : Batch) := b.words.length * 16 + b.leftover

end Kagome.Certificate.Packed
