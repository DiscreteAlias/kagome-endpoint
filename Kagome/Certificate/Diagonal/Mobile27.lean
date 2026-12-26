import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile27

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile27_diag : mobile27.diag = 354965353064855097867808231488 := by decide +kernel

end Kagome.Certificate.Packed
