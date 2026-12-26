import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile18

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile18_diag : mobile18.diag = 770800752062847584329283923080 := by decide +kernel

end Kagome.Certificate.Packed
