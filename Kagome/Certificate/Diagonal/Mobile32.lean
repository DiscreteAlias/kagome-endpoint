import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile32

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile32_diag : mobile32.diag = 231639571376488595685320545368 := by decide +kernel

end Kagome.Certificate.Packed
