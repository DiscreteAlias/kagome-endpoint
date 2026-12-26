import Kagome.Certificate.Data.Triangle00

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

def triangle : Tree := triangle00
theorem triangle_checked : Verified triangle 10026 1166637505392 := triangle00_checked

end Kagome.Certificate.Packed
