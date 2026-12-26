import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile07

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile07_diag : mobile07.diag = 3676271419298682258783158573424 := by decide +kernel

end Kagome.Certificate.Packed
