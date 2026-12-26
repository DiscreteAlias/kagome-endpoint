import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile08

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile08_diag : mobile08.diag = 2385778719756792723387405277176 := by decide +kernel

end Kagome.Certificate.Packed
