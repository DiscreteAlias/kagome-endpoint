import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile34

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile34_diag : mobile34.diag = 171079005149733631329972833400 := by decide +kernel

end Kagome.Certificate.Packed
