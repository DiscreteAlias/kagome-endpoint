import VectorData
set_option autoImplicit false
namespace Kagome.Certificate.Fast.Linear
def vecSum (table : Nat → Nat) : List Nat → Nat
  | [] => 0
  | y::ys => Nat.add (Nat.mul (table (Nat.land y 511)) (ew y)) (vecSum table ys)

def evalCh (m x c : Nat) : Nat :=
  let w := Nat.mul 384 (Nat.add (Nat.mul 64 c) (ring x))
  let d := Nat.land (Nat.shiftRight m w)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  Nat.shiftLeft (Nat.mod (Nat.mul (fW x) d)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
    (Nat.add 1664 (Nat.mul 3328 c))

def rowV (m x : Nat) : Nat :=
  let s := side x
  let a := evalCh m x s
  if Nat.beq s 0 then a else Nat.add a (evalCh m x (Nat.add 6 s))

def collapse (m : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => Nat.add (rowV m x) (collapse m xs)

def fastBlock (table : Nat → Nat) (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x::_ =>
    if Nat.ble xs.length 255 &&
       xs.all (fun y => Nat.ble (side y) 6 && Nat.beq (anchor x) (anchor y))
    then collapse (vecSum table xs) xs
    else blockEval fatom xs xs

def veval (table : Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | xs::gs => Nat.add (fastBlock table xs) (veval table gs)


noncomputable def vectorCheck (a b u v : Nat) (inside : List Nat) (lo hi p count lengths : Nat) : Bool :=
  let gs := cutGroups (unpack 8 count lengths) (clip a b u v inside)
  groupsOK lo hi gs && Nat.beq (veval table gs) p

end Kagome.Certificate.Fast.Linear
