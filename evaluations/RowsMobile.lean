import Kagome.Certificate.Replay
import Kagome.Certificate.Data.Mobile
import Kagome.Certificate.ShiftData

set_option Elab.async false
namespace Kagome.Certificate.Evaluated
theorem mobile_direct :
    Replay.output Packed.mobile = some Shifts.mobile := by native_decide
#print axioms mobile_direct
end Kagome.Certificate.Evaluated
