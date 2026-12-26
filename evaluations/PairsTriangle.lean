import Kagome.Certificate.Exterior
import Kagome.Certificate.Data.Triangle
import Kagome.Certificate.ShiftData

set_option Elab.async false
namespace Kagome.Certificate.Evaluated
theorem triangle_exteriors :
    Exterior.check Packed.triangle Shifts.triangle = true := by native_decide
#print axioms triangle_exteriors
end Kagome.Certificate.Evaluated
