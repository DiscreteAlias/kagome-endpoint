import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile45

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile45_diag : mobile45.diag = 262320559041125225366919012072 := by decide +kernel

end Kagome.Certificate.Packed
