import GroupSegments
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Fast
namespace Linear

def chanTab (s t : Nat) := Nat.land
  (Nat.shiftRight 0xddddddd7dcddddd6ddbdddd5dddaddd4dddd9dd3ddddd8d2dddddd71ddddddd0
    (Nat.add (Nat.mul 32 s) (Nat.mul 4 t))) 15

def shifted (z b : Nat) := Nat.add (Nat.sub z b) (Nat.shiftLeft (Nat.sub b z) 128)
def ew (x : Nat) := shifted (Nat.land (Nat.shiftRight x 17) 2097151) 1048576
def fW (x : Nat) := Nat.mul (scale x) (ew x)

def matchTerm (x y c m : Nat) : Nat :=
  let i := idx (delta x y)
  let a := Nat.mul (Nat.mul (fW x) (ew y)) (shifted m 128)
  if Nat.beq i 13 then Nat.mod a 0xffffffffffffffffffffffffffffffff
  else Nat.shiftLeft (Nat.mod a 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
    (Nat.mul 128 (lane c i))

def fatom (x y : Nat) : Nat :=
  let c := chanTab (side x) (side y)
  if Nat.beq c 13 then 0 else
    let m := mat c (ring x) (ring y)
    if Nat.beq m 128 then 0 else matchTerm x y c m

end Linear
end Kagome.Certificate.Fast
