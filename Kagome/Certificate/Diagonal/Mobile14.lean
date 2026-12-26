import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile14

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile14_diag : mobile14.diag = 1328777154040669844894473229544 := by decide +kernel

end Kagome.Certificate.Packed
