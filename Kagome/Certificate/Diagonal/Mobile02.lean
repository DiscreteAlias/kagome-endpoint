import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile02

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile02_diag : mobile02.diag = 20450928915987251908077021178800 := by decide +kernel

end Kagome.Certificate.Packed
