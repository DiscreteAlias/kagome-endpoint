import Kagome.Certificate.Replay
import Kagome.Certificate.LocalMasks

/-!
A second contraction, formulated as a sum over pairs of equal exteriors.
It never alters a ket to find its bra. Instead it fixes a ring or an
occupied bridge end, deletes the active factors and translates every
spectator relative to the selected ring. The wavefunctions enter as
ordered pairs with their original signed coefficients. Positions are
integers throughout. The hash table only accelerates exact equality.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Exterior
open Packed

structure Focus where
  anchor : Pos
  ring : Fin 64
  coeff : Int
  outside : List Token

def atRing (z : Pos) (t : Token) : Bool := t.pos == z && t.isRing

def exterior (r : Row) (z : Pos) (remove : Option Token) : Focus :=
  let ts := r.tokens.toList
  let j := match ts.find? (atRing z) with
    | some t => t.label
    | none => 0
  let rest := ts.filterMap fun t =>
    if atRing z t || some t == remove then none
    else some (Token.mk (t.pos.minus z) t.label)
  ⟨z, ⟨j%64, Nat.mod_lt _ (by decide)⟩, r.coeff, rest⟩

/-- Enumerate changed rings, leaving every bridge in the exterior. -/
def rings (rs : List Row) : List Focus := rs.flatMap fun r =>
  r.tokens.toList.filterMap fun t =>
    if t.isRing then some (exterior r t.pos none) else none

/-- Enumerate the occupied bridges seen from side s. The second endpoint
sees side s+3. Its central ring may still be in the background label. -/
def ends (s : Nat) (rs : List Row) : List Focus := rs.flatMap fun r =>
  r.tokens.toList.filterMap fun t =>
    if t.label == 64 + s%3 then
      let z := if s < 3 then t.pos else t.pos.plus (step (s%3))
      some (exterior r z (some t))
    else none

def factor (us : List Token) : Int :=
  let labels := us.filterMap fun u => if u.isRing then some u.label else none
  6 ^ (5-labels.length) * labels.foldl (fun v j => v * ringNorm j) 1

def localValue (op : Bond) (j k : Fin 64) : Int :=
  let e := Local.occupancy op j.val k.val
  match op with
  | .cycle | .create _ => e.h
  | .radial _ => e.p

def deposit (z d : Pos) (v : Int) := if d = z then v else 0

def displaced (op : Bond) (z d : Pos) (v : Int) :=
  match op with
  | .create _ => deposit z d v + deposit z d.opposite v
  | _ => deposit z d v

def pair (op : Bond) (z : Pos) (x y : Focus) : Int :=
  displaced op z (x.anchor.minus y.anchor)
    (factor x.outside * x.coeff * y.coeff * localValue op x.ring y.ring)

/-- The mathematical sum. Both lists are traversed in full. -/
def bilinear (op : Bond) (z : Pos) (xs ys : List Focus) : Int :=
  (xs.map fun x => (ys.map fun y =>
    if y.outside == x.outside then pair op z x y else 0).sum).sum

def sides := [0,1,2,3,4,5]
def kinetic (rs : List Row) (z : Pos) :=
  bilinear .cycle z (rings rs) (rings rs)
def hopping (rs : List Row) (z : Pos) :=
  (sides.map fun s => bilinear (.create s) z (ends s rs) (rings rs)).sum
def density (rs : List Row) (z : Pos) :=
  (sides.map fun s => bilinear (.radial s) z (ends s rs) (ends s rs)).sum

abbrev Buckets := Std.HashMap (List Token) (List Focus)
abbrev Acc := Std.HashMap Pos Int
def bucket (ys : List Focus) : Buckets :=
  ys.foldr (fun y m => m.insert y.outside (y :: m.getD y.outside [])) ∅

def tabulate (op : Bond) : Array (Array Int) :=
  Array.ofFn fun j : Fin 64 => Array.ofFn fun k : Fin 64 => localValue op j k

def credit (m : Acc) (d : Pos) (v : Int) : Acc :=
  if v == 0 then m else m.insert d (m.getD d 0 + v)

def update (op : Bond) (m : Acc) (d : Pos) (v : Int) : Acc :=
  match op with
  | .create _ => credit (credit m d v) d.opposite v
  | _ => credit m d v

def inner (op : Bond) (table : Array (Array Int)) (x : Focus) (f : Int)
    (m : Acc) (y : Focus) : Acc :=
  update op m (x.anchor.minus y.anchor) (f * y.coeff * table[x.ring.val]![y.ring.val]!)

def takeRow (op : Bond) (table : Array (Array Int)) (b : Buckets)
    (m : Acc) (x : Focus) : Acc :=
  (b.getD x.outside []).foldl (inner op table x (factor x.outside * x.coeff)) m

def pass (op : Bond) (xs : List Focus) (b : Buckets) (m : Acc) : Acc :=
  xs.foldl (takeRow op (tabulate op) b) m

def sideStep (rs : List Row) (b : Buckets) (m : Acc × Acc) (s : Nat) : Acc × Acc :=
  let xs := ends s rs
  (pass (.create s) xs b m.1,pass (.radial s) xs (bucket xs) m.2)

def compute (rs : List Row) : Acc × Acc × Acc :=
  let xs := rings rs
  let b := bucket xs
  (pass .cycle xs b ∅,sides.foldl (sideStep rs b) (∅,∅))

abbrev Table := List (Pos × Columns)

def expected (ds : Table) (f : Columns → Int) (z : Pos) : Int :=
  match ds.find? (fun e => e.1 == z) with
  | none => 0
  | some e => f e.2

/-- Check every possible nonzero position on either side. -/
def agrees (m : Acc) (ds : Table) (f : Columns → Int) : Bool :=
  m.toList.all (fun e => e.2 == expected ds f e.1) &&
  ds.all (fun e => m.getD e.1 0 == f e.2)

def check (t : Tree) (ds : Table) : Bool :=
  let m := compute (Replay.decoded t)
  agrees m.1 ds Columns.ringKinetic &&
  agrees m.2.1 ds Columns.radialHopping &&
  agrees m.2.2 ds Columns.radialDensity

def Formula (t : Tree) (ds : Table) : Prop :=
  ∀ z : Pos,
    kinetic (Replay.decoded t) z = expected ds Columns.ringKinetic z ∧
    hopping (Replay.decoded t) z = expected ds Columns.radialHopping z ∧
    density (Replay.decoded t) z = expected ds Columns.radialDensity z

end Kagome.Certificate.Exterior

