import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile56

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile56_diag : mobile56.diag = 103015801452374670590388995808 := by decide +kernel

end Kagome.Certificate.Packed
