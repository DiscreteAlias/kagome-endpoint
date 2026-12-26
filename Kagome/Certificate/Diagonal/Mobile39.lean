import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile39

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile39_diag : mobile39.diag = 92798090008757258465734436880 := by decide +kernel

end Kagome.Certificate.Packed
