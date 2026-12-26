import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile47

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile47_diag : mobile47.diag = 190906987513684682272150382424 := by decide +kernel

end Kagome.Certificate.Packed
