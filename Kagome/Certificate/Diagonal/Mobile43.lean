import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile43

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile43_diag : mobile43.diag = 42843686370330571764451905912 := by decide +kernel

end Kagome.Certificate.Packed
