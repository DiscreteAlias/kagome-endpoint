import Kagome.Certificate.Labels
import Kagome.Certificate.Data.Mobile30

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile30_legal : mobile30.legal = true := by decide +kernel

end Kagome.Certificate.Packed
