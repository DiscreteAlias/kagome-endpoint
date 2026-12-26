import Align
import Kagome.Certificate.FastCode

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Kagome.Certificate.Fast.Quick
open Packed Exterior

def coord (x : Nat) := Nat.add (Nat.add x (Nat.mul 23 (Nat.div x 9))) 68

def take (w i : Nat) (xs : List Nat) : List Nat :=
  let j := label w i
  bif Nat.beq j 0 then xs else
    Nat.add j (Nat.mul (coord (location w i)) 128) :: xs

def words (w : Nat) : List Nat :=
  take w 0 (take w 1 (take w 2 (take w 3 (take w 4 (take w 5 (take w 6 (take w 7 [])))))))

def value (w : Nat) :=
  bif Nat.beq (Nat.land w 1048576) 0 then Nat.add (mag w) 1048576 else Nat.sub 1048576 (mag w)

def base (t : Nat) := Nat.div t 128

def advance (p l : Nat) :=
  bif Nat.beq l 64 then Nat.add p 32 else
  bif Nat.beq l 65 then Nat.add p 1 else Nat.sub p 31

def collect (p rem : Nat) : List Nat → Nat × Nat
  | [] => (0,0)
  | u :: us =>
    let r := collect p rem us
    bif Nat.beq (Nat.div u 64) (Nat.mul p 2) then (Nat.mod u 64, r.2) else
    bif Nat.beq u rem then r else
    (r.1, Nat.add (Nat.sub (Nat.add u 34304) (Nat.mul p 128)) (Nat.shiftLeft r.2 16))

def event (w : Nat) (xs : List Nat) (p rem side : Nat) :=
  let r := collect p rem xs
  Nat.add (Nat.add side (Nat.mul 8 r.1))
    (Nat.add (Nat.mul 512 p) (Nat.add (Nat.mul 131072 (value w))
      (Nat.add (Nat.mul 274877906944 (Nat.div (mass w) (wgt r.1)))
               (Nat.shiftLeft r.2 64))))

def scan (w : Nat) (xs : List Nat) : List Nat → List Nat
  | [] => []
  | u :: us =>
    let tail := scan w xs us
    let j := Nat.mod u 128
    let p := base u
    bif Nat.ble j 63 then event w xs p 0 0 :: tail else
      event w xs p u (Nat.sub j 63) ::
      event w xs (advance p j) u (Nat.sub j 60) :: tail

def solve (w : Nat) := scan w (words w) (words w)


end Kagome.Certificate.Fast.Quick
