import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile37

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile37_diag : mobile37.diag = 160028446398745531549552374240 := by decide +kernel

end Kagome.Certificate.Packed
