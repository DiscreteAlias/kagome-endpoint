import Kagome.Certificate.CheckTriangleTable
import Kagome.Certificate.CheckMobileTable
import Groups

/-! Adversarial checks for proposed totals and group boundaries. -/
namespace Kagome.Certificate.Fast
set_option maxHeartbeats 50000000
set_option Elab.async false

-- A nonzero magnitude at an unrecognised displacement cannot cancel.
example : checked (triangleExpected+1) Shifts.triangle = false := by decide +kernel
example : checked (mobileExpected+1) Shifts.mobile = false := by decide +kernel

-- Changing either sign lane of a diagonal-position kinetic term must fail.
example : checked (triangleExpected + (1 <<< (128*lane 0 6))) Shifts.triangle = false := by
  decide +kernel
example : checked (mobileExpected + (1 <<< (128*(lane 0 6+1)))) Shifts.mobile = false := by
  decide +kernel

-- Missing support, extra mass, a split equal key and a mixed group.
example : checked triangleExpected Shifts.triangle.tail = false := by decide +kernel
example : checked mobileExpected ((⟨9,9⟩,{ringKinetic:=1})::Shifts.mobile) = false := by
  decide +kernel
example : groupsOK 0 2 [[1],[2]] = false := by decide +kernel
example : groupsOK 0 2 [[1,2^64]] = false := by decide +kernel
example : groupsOK 0 2 [[1,2],[2^64]] = true := by decide +kernel
example : groupsOK 0 2 [[0]] = false := by decide +kernel
end Kagome.Certificate.Fast
