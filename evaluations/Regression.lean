import Kagome.Certificate.Exterior
import Kagome.Certificate.Data.Mobile
import Kagome.Certificate.ShiftData

/-! Optional program-level comparison. No proof imports this file. -/
set_option autoImplicit false
open Kagome.Certificate

def main : IO Unit := do
  let some table := Replay.output Packed.mobile | throw (IO.userError "direct evaluation failed")
  unless table == Shifts.mobile do throw (IO.userError "mobile direct mismatch")
  unless Exterior.check Packed.mobile Shifts.mobile do throw (IO.userError "mobile pair mismatch")
  IO.println "Both mobile programs agree with all entries"
