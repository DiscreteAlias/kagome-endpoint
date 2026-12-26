import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Triangle00

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem triangle00_diag : triangle00.diag = 17880136170137755981686008928 := by decide +kernel

end Kagome.Certificate.Packed
