import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile15

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile15_diag : mobile15.diag = 1107637112677023203936765050752 := by decide +kernel

end Kagome.Certificate.Packed
