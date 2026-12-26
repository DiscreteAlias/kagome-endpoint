import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile51

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile51_diag : mobile51.diag = 132701083226176230794923383240 := by decide +kernel

end Kagome.Certificate.Packed
