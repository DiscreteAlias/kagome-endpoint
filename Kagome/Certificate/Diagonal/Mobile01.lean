import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile01

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile01_diag : mobile01.diag = 169095321428339193592418833350528 := by decide +kernel

end Kagome.Certificate.Packed
