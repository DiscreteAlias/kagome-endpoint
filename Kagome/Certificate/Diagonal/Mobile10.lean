import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile10

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile10_diag : mobile10.diag = 2098611102949455309730557125832 := by decide +kernel

end Kagome.Certificate.Packed
