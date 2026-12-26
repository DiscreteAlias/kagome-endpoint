import Kagome.Certificate.Data.Triangle
import Kagome.Certificate.Checks.Triangle00

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed


theorem triangle_legal : triangle.legal = true := triangle00_legal

end Kagome.Certificate.Packed
