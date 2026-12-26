import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile17

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile17_diag : mobile17.diag = 794878798572525674041045538736 := by decide +kernel

end Kagome.Certificate.Packed
