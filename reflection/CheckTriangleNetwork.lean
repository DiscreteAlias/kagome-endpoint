import TriangleNetwork
import Align
import Kagome.Certificate.FastCode
import Kagome.Certificate.Data.Triangle

namespace Kagome.Certificate.Fast
#print axioms triangleEventsPerm

/-- The final permutation follows from the single pending source equality. -/
theorem triangleEvents_of_alignment
    (h : Packed.triangle.rows.flatMap codes =
      (decodeBlocks 192 256 triangleEventsSrc).filter (· != 0)) :
    (Packed.triangle.rows.flatMap codes).Perm
      ((decodeBlocks 192 256 triangleEventsDst).filter (· != 0)) := by
  rw [h]
  exact triangleEventsPerm.filter (· != 0)

#print axioms triangleEvents_of_alignment
end Kagome.Certificate.Fast
