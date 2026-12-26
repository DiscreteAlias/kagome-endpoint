import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile13

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile13_diag : mobile13.diag = 1429507799128415370606348437376 := by decide +kernel

end Kagome.Certificate.Packed
