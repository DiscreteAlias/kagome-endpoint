import Lean.Elab.Term

/-! Chunked hexadecimal witness literals. Only the closed Nat literal
survives elaboration. Source and destination consistency are checked
independently by kernel proofs. -/
open Lean
elab:max "packedHex" n:num : term => do
  let some s := n.raw.isLit? numLitKind | throwError "Expected unsigned input"
  unless s.startsWith "0x" && s.utf8ByteSize > 2 && !s.contains '_' do
    throwError "Expected hexadecimal input"
  let mut v := 0
  let mut first := 2
  while first < s.utf8ByteSize do
    let last := min (first+192) s.utf8ByteSize
    let piece := s.extract ⟨first⟩ ⟨last⟩
    let some t := Syntax.decodeNatLitVal? ("0x" ++ piece) | throwError "Invalid digits"
    v := (v <<< (4 * (last-first))) + t
    first := last
  return mkRawNatLit v

example : packedHex 0x0000ff = 255 := by rfl
example : packedHex 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 2^1028 - 1 := by decide +kernel
