import Kagome.Certificate.Replay
import Kagome.Certificate.Data.Triangle
import Kagome.Certificate.ShiftData

set_option Elab.async false
namespace Kagome.Certificate.Evaluated
theorem triangle_direct :
    Replay.output Packed.triangle = some Shifts.triangle := by native_decide
#print axioms triangle_direct
end Kagome.Certificate.Evaluated
