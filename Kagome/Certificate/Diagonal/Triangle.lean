import Kagome.Certificate.Data.Triangle
import Kagome.Certificate.Diagonal.Triangle00

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed


theorem triangle_diag : triangle.diag = 1813138664544 + base * 15508545984 := triangle00_diag

end Kagome.Certificate.Packed
