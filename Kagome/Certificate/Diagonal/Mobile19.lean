import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile19

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile19_diag : mobile19.diag = 754740589044466616958938452944 := by decide +kernel

end Kagome.Certificate.Packed
