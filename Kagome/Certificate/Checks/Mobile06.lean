import Kagome.Certificate.Labels
import Kagome.Certificate.Data.Mobile06

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile06_legal : mobile06.legal = true := by decide +kernel

end Kagome.Certificate.Packed
