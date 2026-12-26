import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile55

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile55_diag : mobile55.diag = 107432267796490965206359447824 := by decide +kernel

end Kagome.Certificate.Packed
