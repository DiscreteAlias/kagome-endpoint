import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile12

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile12_diag : mobile12.diag = 1451885235418162686714965951784 := by decide +kernel

end Kagome.Certificate.Packed
