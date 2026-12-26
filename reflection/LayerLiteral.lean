import Lean.Elab.Term

/-!
Interpret compact switch settings as data in a single natural number.
Neither parser nor generator has a role in the permutation proof.
-/
open Lean
namespace Kagome.Certificate.Fast.Flat
private def spreadFields (w u k x : Nat) : Nat := Id.run do
  let mut m := x
  for i in [0:k] do
    let t := 1 <<< (k-1-i)
    let mut g := (1 <<< (u*t)) - 1
    let mut stride := w*t
    for _ in [0:i+1] do
      g := g ||| (g <<< stride)
      stride := stride + stride
    m := (m ||| (m <<< ((w-u)*t))) &&& g
  return m

private partial def hexPiece (s : String) (first last : Nat) : Option Nat := do
  if last-first ≤ 192 then
    Syntax.decodeNatLitVal? ("0x" ++ s.extract ⟨first⟩ ⟨last⟩)
  else
    let mid := first+(last-first)/2
    let hi ← hexPiece s first mid
    let lo ← hexPiece s mid last
    return (hi <<< (4 * (last-mid))) + lo

elab:max "switchFlags" w:num u:num k:num s:str : term => do
  let some raw := s.raw.isLit? strLitKind | throwError "Expected hexadecimal digit string"
  let some v := hexPiece raw 1 (raw.utf8ByteSize-1) | throwError "Invalid hexadecimal digits"
  return mkRawNatLit (spreadFields w.getNat u.getNat k.getNat v)

end Kagome.Certificate.Fast.Flat
