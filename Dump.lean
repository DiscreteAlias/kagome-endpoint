import Kagome.Certificate.Readback
import Kagome.Certificate.Data.Triangle
import Kagome.Certificate.Data.Mobile

/-! Decode the exact terms in the theorem and emit byte-comparable source rows. -/
open Kagome.Certificate.Packed

def render (w : Nat) : String := Id.run do
  let mut line := toString (amplitude w)
  for i in [:8] do
    let j := label w i
    if j != 0 then
      let t := location w i
      line := line ++ s!" {t / 9} {(t%9 : Nat) - (4 : Int)} {j}"
  return line

def main (args : List String) : IO Unit := do
  let t ← match args with
    | ["triangle"] => pure triangle
    | ["mobile"] => pure mobile
    | _ => throw (IO.userError "expected triangle or mobile")
  let out ← IO.getStdout
  for w in t.rows do
    out.putStrLn (render w)
