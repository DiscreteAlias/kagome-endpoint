import Network

/-! Reject a partial-lane mask, overlapping swaps, and a partner past the
end. Also check that a plausible destination with the last value changed
does not pass the same controls. -/
open Kagome.Certificate.Fast

example : maskOK 8 4 0x00ff00ff = true := by decide +kernel
example : maskOK 8 4 0x00fe00ff = false := by decide +kernel
example : internalOK 8 4 1 0x0000ffff = false := by decide +kernel
example : internalOK 8 4 2 0xff000000 = false := by decide +kernel

def demoNet : Net := .split 1 3 0 (.leaf [(1,5)]) (.leaf [])
def demoSrc : List Nat := [0x04030201,0x08070605]
def demoDst : List Nat := [0x03040506,0x08070201]
theorem example_route : (decodeBlocks 8 4 demoSrc).Perm (decodeBlocks 8 4 demoDst) :=
  certify 8 4 demoNet demoSrc demoDst (by decide +kernel)

example : (run 8 4 demoNet demoSrc == some [0x03040506,0x09070201]) = false := by
  decide +kernel

#print axioms example_route
