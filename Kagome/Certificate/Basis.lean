import Std

/-!
Six-site ring basis and local matrix elements of twice the saturation cost.

Bit `s` of an occupation mask denotes a down spin at site `s`. Each cycle
contains the six ring edges. A bridge on side `s` meets sites `s` and
`(s+1) % 6`. The bridge has two ends, on different cycles.
-/

namespace Kagome.Certificate

/-- Population of the six low bits. -/
def pop6 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
  ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1)

def oneFlip (m : Nat) (a b c d e f : Int) : Int :=
  match m with
  | 1 => a
  | 2 => b
  | 4 => c
  | 8 => d
  | 16 => e
  | 32 => f
  | _ => 0

/-- Coefficient of an occupation mask in a ring label. Label 0 is the crystal. -/
def basis (j m : Nat) : Int :=
  match j with
  | 0  => oneFlip m 1 (-1) 1 (-1) 1 (-1)
  | 1  => if m = 0 then 1 else 0
  | 2  => oneFlip m 1 1 1 1 1 1
  | 4  => oneFlip m 2 1 (-1) (-2) (-1) 1
  | 8  => oneFlip m 0 1 1 0 (-1) (-1)
  | 16 => oneFlip m 2 (-1) (-1) 2 (-1) (-1)
  | 32 => oneFlip m 0 1 (-1) 0 1 (-1)
  | _  => if j < 64 ∧ j = m then 1 else 0

def flips (j : Nat) : Nat :=
  if j = 0 then 1 else if j = 1 then 0 else pop6 j

def gram (j k : Nat) : Int :=
  (List.range 64).foldl (fun acc m => acc + basis j m * basis k m) 0

def weight (j : Nat) : Int := gram j j

/-- `create s` takes a spin from the occupied bridge to a ring site.
Its transpose is accounted for separately at the opposite displacement.
`radial s` includes only the density cost when this bridge is occupied. -/
inductive Bond where
  | cycle
  | create (s : Nat)
  | radial (s : Nat)
  deriving Repr, BEq

structure Entry where
  bra : Nat
  h : Int
  p : Int
  deriving Repr, BEq, Inhabited

/-- Matrix elements in the unnormalised basis. `h` is independent of Δ,
and `p` is its coefficient. The diagonal 2n of a bridge is added globally. -/
def matrixElement (op : Bond) (ket bra : Nat) : Entry := Id.run do
  let mut h : Int := 0
  let mut p : Int := 0
  for m in [0:64] do
    let u := basis ket m
    if u == 0 then continue
    let uv := u * basis bra m
    match op with
    | .cycle =>
      h := h + 2 * (pop6 m : Int) * uv
      for s in [0:6] do
        let a := 1 <<< s
        let b := 1 <<< ((s + 1) % 6)
        let left := (m &&& a) != 0
        let right := (m &&& b) != 0
        if left != right then
          h := h + u * basis bra (m ^^^ a ^^^ b)
        if left && right then p := p + 2 * uv
    | .create s =>
      for i in [s, (s + 1) % 6] do
        let a := 1 <<< i
        if (m &&& a) == 0 then h := h + u * basis bra (m ||| a)
    | .radial s =>
      for i in [s, (s + 1) % 6] do
        if (m &&& (1 <<< i)) != 0 then p := p + 2 * uv
  return ⟨bra, h, p⟩

structure Tables where
  weights : Array Int
  cycles : Array (Array Entry)
  creations : Array (Array (Array Entry))
  radials : Array (Array (Array Entry))
  deriving Inhabited

def makeBlock (op : Bond) : Except String (Array (Array Entry)) := do
  let mut block := #[]
  for ket in [0:64] do
    let mut row := #[]
    for bra in [0:64] do
      let entry := matrixElement op ket bra
      if entry.h == 0 && entry.p == 0 then continue
      let change := match op with | .create _ => 1 | _ => 0
      if flips bra != flips ket + change then throw "operator changed the total charge"
      if op == .cycle && (ket == 0 || bra == 0) then throw "cycle couples to the crystal"
      row := row.push entry
    block := block.push row
  return block

/-- Validate all 64×64 overlaps and the occupation of every nonzero basis
component before tabulating all nonzero local transitions. -/
def makeTables : Except String Tables := do
  let mut weights := #[]
  for j in [0:64] do
    let w := weight j
    if w <= 0 then throw "zero ring weight"
    if j == 0 && w != 6 then throw "incorrect crystal norm"
    weights := weights.push w
    for m in [0:64] do
      if basis j m != 0 && pop6 m != flips j then throw "mixed occupation ring"
      if m != j && gram j m != 0 then throw "nonorthogonal ring basis"
  let cycles ← makeBlock .cycle
  let mut creations := #[]
  let mut radials := #[]
  for s in [0:6] do
    creations := creations.push (← makeBlock (.create s))
    radials := radials.push (← makeBlock (.radial s))
  return ⟨weights, cycles, creations, radials⟩

end Kagome.Certificate
