import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile36

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile36_diag : mobile36.diag = 157025217482928605471798596104 := by decide +kernel

end Kagome.Certificate.Packed
