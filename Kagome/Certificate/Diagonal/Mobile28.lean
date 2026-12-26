import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile28

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile28_diag : mobile28.diag = 332427125343007671642996585792 := by decide +kernel

end Kagome.Certificate.Packed
