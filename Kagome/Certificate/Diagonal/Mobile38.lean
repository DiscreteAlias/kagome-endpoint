import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile38

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile38_diag : mobile38.diag = 119984125711331980281615406032 := by decide +kernel

end Kagome.Certificate.Packed
