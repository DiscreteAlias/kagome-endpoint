import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile04

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile04_diag : mobile04.diag = 7869247746987031196088612879504 := by decide +kernel

end Kagome.Certificate.Packed
