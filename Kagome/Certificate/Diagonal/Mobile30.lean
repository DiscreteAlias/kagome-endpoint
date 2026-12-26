import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile30

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile30_diag : mobile30.diag = 282690536044003143936506073504 := by decide +kernel

end Kagome.Certificate.Packed
