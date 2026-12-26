import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile25

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile25_diag : mobile25.diag = 363223708791512445885869631840 := by decide +kernel

end Kagome.Certificate.Packed
