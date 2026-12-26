import Kagome.Certificate.CanonicalAsc
import Kagome.Certificate.CanonicalKeys

/-! Small kernel reductions for malformed rows and sorted-key boundaries. -/
set_option autoImplicit false
namespace Kagome.Certificate.Packed
open Fast

private def threeSlots (amplitude a b c : Nat) :=
  amplitude + (a <<< 21) + (b <<< 34) + (c <<< 47)

-- The ring and the two different bridges can share the origin.
example : shape (threeSlots 1 513 576 577) = true := by decide +kernel
-- Repeated ring site, repeated bridge, and bridge before ring.
example : shape (threeSlots 1 513 514 0) = false := by decide +kernel
example : shape (threeSlots 1 576 576 0) = false := by decide +kernel
example : shape (threeSlots 1 576 513 0) = false := by decide +kernel
-- Hidden nonzero location, hole, coordinate outside the window, wrong origin.
example : shape (threeSlots 1 576 128 0) = false := by decide +kernel
example : shape (threeSlots 1 576 0 577) = false := by decide +kernel
example : shape (threeSlots 1 576 (45*128+1) 0) = false := by decide +kernel
example : shape (threeSlots 1 704 0 0) = false := by decide +kernel
-- Reject both zero signs. A sign change cannot generate a fresh token key.
example : shape (threeSlots 0 576 0 0) = false := by decide +kernel
example : shape (threeSlots 1048576 576 0 0) = false := by decide +kernel
example : shape (threeSlots 1000001 576 0 0) = false := by decide +kernel
example : fastKey (threeSlots 1 576 0 0) = fastKey (threeSlots 1048580 576 0 0) :=
  by decide +kernel

-- Check partial final blocks, duplicates inside and across blocks, unsorted
-- or concealed values, and an attempt to consume the reserved comparison bit.
example : ascending 8 2 3 [0x0201,0x03,0] = true := by decide +kernel
example : ascending 8 2 3 [0x0101,0x03,0] = false := by decide +kernel
example : ascending 8 2 3 [0x0201,0x02,0] = false := by decide +kernel
example : ascending 8 2 3 [0x0102,0x03,0] = false := by decide +kernel
example : ascending 8 2 3 [0x0201,0x0403,0] = false := by decide +kernel
example : ascending 8 2 3 [0x0201,0x03,1] = false := by decide +kernel
example : ascending 8 2 3 [0x0201,0x80,0] = false := by decide +kernel

end Kagome.Certificate.Packed
