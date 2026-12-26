import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile26

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile26_diag : mobile26.diag = 416877129589078440875437147464 := by decide +kernel

end Kagome.Certificate.Packed
