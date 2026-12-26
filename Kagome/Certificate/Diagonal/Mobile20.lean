import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile20

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile20_diag : mobile20.diag = 681933703319419447597399335936 := by decide +kernel

end Kagome.Certificate.Packed
