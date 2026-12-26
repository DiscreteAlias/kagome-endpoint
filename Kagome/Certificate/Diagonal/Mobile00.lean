import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile00

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile00_diag : mobile00.diag = 456630551614947241157961026070288 := by decide +kernel

end Kagome.Certificate.Packed
