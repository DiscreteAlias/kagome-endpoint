import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile49

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile49_diag : mobile49.diag = 164182703791234030464623693712 := by decide +kernel

end Kagome.Certificate.Packed
