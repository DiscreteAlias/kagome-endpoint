import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile40

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile40_diag : mobile40.diag = 75291971074787163233679335688 := by decide +kernel

end Kagome.Certificate.Packed
