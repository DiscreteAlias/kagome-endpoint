import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile33

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile33_diag : mobile33.diag = 206309051394185958937535730432 := by decide +kernel

end Kagome.Certificate.Packed
