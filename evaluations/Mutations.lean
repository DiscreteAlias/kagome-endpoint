import Kagome.Certificate.Exterior
import Kagome.Certificate.Data.Triangle
import Kagome.Certificate.ShiftData

/-! Runtime controls for the two evaluations. These add no proof dependencies. -/
set_option autoImplicit false
open Kagome.Certificate

private def variants : List (String × Exterior.Table) :=
  let ds := Shifts.triangle
  let edit := fun (z : Pos) (f : Columns → Columns) =>
    ds.map fun e => if e.1 = z then (e.1, f e.2) else e
  [("ring kinetic +1", edit .origin (fun c => {c with ringKinetic := c.ringKinetic + 1})),
   ("radial hop sign", edit ⟨-1,0⟩ (fun c => {c with radialHopping := -c.radialHopping})),
   ("zero-shift hop halved", edit .origin (fun c => {c with radialHopping := c.radialHopping / 2})),
   ("off-axis density +1", edit ⟨1,-1⟩ (fun c => {c with radialDensity := c.radialDensity + 1})),
   ("missing shift", ds.drop 1),
   ("spurious shift", (⟨10,-11⟩,{radialDensity := 1}) :: ds)]

def main : IO Unit := do
  let t := Packed.triangle
  let some out := Replay.output t | throw (IO.userError "direct control failed")
  let m := Exterior.compute (Replay.decoded t)
  let matchesAll := fun ds =>
    Exterior.agrees m.1 ds Columns.ringKinetic &&
    Exterior.agrees m.2.1 ds Columns.radialHopping &&
    Exterior.agrees m.2.2 ds Columns.radialDensity
  unless out == Shifts.triangle && matchesAll Shifts.triangle do
    throw (IO.userError "unmodified positive control failed")
  IO.println "Both computations accept the original table"
  for (name,ds) in variants do
    if out == ds || matchesAll ds then throw (IO.userError ("accepted mutation " ++ name))
    IO.println ("Both computations reject " ++ name)
  let w := t.rows.head!
  let dup : Packed.Tree := .leaf ⟨[], w + (w <<< 125), 2⟩
  unless (Replay.output dup).isNone do throw (IO.userError "accepted duplicate")
  IO.println "Direct computation rejects a repeated word"

