import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile16

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile16_diag : mobile16.diag = 1015704650015099681322941838288 := by decide +kernel

end Kagome.Certificate.Packed
