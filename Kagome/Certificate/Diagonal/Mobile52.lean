import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile52

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile52_diag : mobile52.diag = 136722479277251098331085216072 := by decide +kernel

end Kagome.Certificate.Packed
