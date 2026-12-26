import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile46

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile46_diag : mobile46.diag = 215989121040182093666073227712 := by decide +kernel

end Kagome.Certificate.Packed
