import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile57

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile57_diag : mobile57.diag = 97315677110405943736353287088 := by decide +kernel

end Kagome.Certificate.Packed
