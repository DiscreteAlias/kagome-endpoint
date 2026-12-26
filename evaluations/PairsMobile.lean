import Kagome.Certificate.Exterior
import Kagome.Certificate.Data.Mobile
import Kagome.Certificate.ShiftData

set_option Elab.async false
namespace Kagome.Certificate.Evaluated
theorem mobile_exteriors :
    Exterior.check Packed.mobile Shifts.mobile = true := by native_decide
#print axioms mobile_exteriors
end Kagome.Certificate.Evaluated
