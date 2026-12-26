import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile11

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile11_diag : mobile11.diag = 1745907983647125519350786122800 := by decide +kernel

end Kagome.Certificate.Packed
