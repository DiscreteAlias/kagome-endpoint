import Kagome.Certificate.CanonicalQuick
import Kagome.Certificate.Data.Mobile15

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile15_shaped : mobile15.shaped = true := quick_sound (by decide +kernel)

end Kagome.Certificate.Packed
