import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile09

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile09_diag : mobile09.diag = 2451917871152893310859897892560 := by decide +kernel

end Kagome.Certificate.Packed
