import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile44

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile44_diag : mobile44.diag = 313350270693671932097775547800 := by decide +kernel

end Kagome.Certificate.Packed
