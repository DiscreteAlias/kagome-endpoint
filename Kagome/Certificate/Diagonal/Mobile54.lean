import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile54

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile54_diag : mobile54.diag = 122113749321757708212901598112 := by decide +kernel

end Kagome.Certificate.Packed
