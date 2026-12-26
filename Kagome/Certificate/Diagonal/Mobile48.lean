import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile48

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile48_diag : mobile48.diag = 175876626056612547852774831336 := by decide +kernel

end Kagome.Certificate.Packed
