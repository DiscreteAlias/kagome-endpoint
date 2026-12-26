import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile59

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile59_diag : mobile59.diag = 82659969786399043346749344720 := by decide +kernel

end Kagome.Certificate.Packed
