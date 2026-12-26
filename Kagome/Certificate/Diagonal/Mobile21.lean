import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile21

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile21_diag : mobile21.diag = 590475811579836409361776480824 := by decide +kernel

end Kagome.Certificate.Packed
