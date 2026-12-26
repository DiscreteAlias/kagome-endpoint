import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile05

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile05_diag : mobile05.diag = 6467137666147542523202499297384 := by decide +kernel

end Kagome.Certificate.Packed
