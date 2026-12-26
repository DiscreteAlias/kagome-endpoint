import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile22

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile22_diag : mobile22.diag = 539166331838184483762123618024 := by decide +kernel

end Kagome.Certificate.Packed
