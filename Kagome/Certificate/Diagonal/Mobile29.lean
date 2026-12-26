import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile29

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile29_diag : mobile29.diag = 284667518773235461556130521424 := by decide +kernel

end Kagome.Certificate.Packed
