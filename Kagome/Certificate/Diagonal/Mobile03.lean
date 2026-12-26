import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile03

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile03_diag : mobile03.diag = 20134589456083998599219063967984 := by decide +kernel

end Kagome.Certificate.Packed
