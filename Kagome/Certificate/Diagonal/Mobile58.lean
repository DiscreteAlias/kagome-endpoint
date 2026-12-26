import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile58

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile58_diag : mobile58.diag = 95565453265484280372573920328 := by decide +kernel

end Kagome.Certificate.Packed
