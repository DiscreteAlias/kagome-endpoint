import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile23

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile23_diag : mobile23.diag = 398031762038154116235768654048 := by decide +kernel

end Kagome.Certificate.Packed
