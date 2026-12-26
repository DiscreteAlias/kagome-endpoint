import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile53

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile53_diag : mobile53.diag = 121874562612321865340605959120 := by decide +kernel

end Kagome.Certificate.Packed
