import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile06

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile06_diag : mobile06.diag = 4396500897016723061397991689816 := by decide +kernel

end Kagome.Certificate.Packed
