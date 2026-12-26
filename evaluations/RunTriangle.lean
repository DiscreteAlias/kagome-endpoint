import Kagome.Certificate.FastAssembly
import Kagome.Certificate.CheckTriangleTable
import Kagome.Certificate.Data.Triangle

/-! Runtime diagnostic for exactly the same definitions as the kernel proof.
No theorem imports this program or the results it prints. -/
set_option autoImplicit false
open Kagome.Certificate Kagome.Certificate.Fast

private def collect (xs : List Nat) :=
  let grouped := xs.foldl (fun (gs : List (List Nat)) x =>
    match gs with
    | (y::ys)::rest =>
      if extKey x == extKey y then (x::y::ys)::rest else [x]::gs
    | _ => [x]::gs) []
  grouped.reverse

def main : IO Unit := do
  let xs := Packed.triangle.rows.flatMap codes
  unless xs.length == 40390 do throw (IO.userError "triangle event count")
  let gs := collect xs.mergeSort
  unless gs.length == 10665 && groupsOK 0 (2^128) gs do
    throw (IO.userError "group boundaries")
  let n := (gs.map (fun g => g.length*g.length)).sum
  unless n == 626446 do throw (IO.userError "pair count")
  let p := groupEval atom gs
  unless p == triangleExpected && checked p Shifts.triangle do
    throw (IO.userError "triangle total or shift mismatch")
  IO.println s!"Lean runtime only. {xs.length} events, {gs.length} groups, {n} pairs, all three columns match."
