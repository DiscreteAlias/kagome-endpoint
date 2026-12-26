import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile42

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile42_diag : mobile42.diag = 57689964950551001723291038440 := by decide +kernel

end Kagome.Certificate.Packed
