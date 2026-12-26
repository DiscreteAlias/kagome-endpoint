import Kagome.Certificate.CanonicalQuick
import Kagome.Certificate.Data.Mobile54

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile54_shaped : mobile54.shaped = true := quick_sound (by decide +kernel)

end Kagome.Certificate.Packed
