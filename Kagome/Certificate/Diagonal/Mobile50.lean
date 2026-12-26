import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile50

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile50_diag : mobile50.diag = 139853965310171211092754340344 := by decide +kernel

end Kagome.Certificate.Packed
