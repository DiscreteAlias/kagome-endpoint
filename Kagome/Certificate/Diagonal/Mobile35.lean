import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile35

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile35_diag : mobile35.diag = 149874211059259351471141553424 := by decide +kernel

end Kagome.Certificate.Packed
