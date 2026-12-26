import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile41

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile41_diag : mobile41.diag = 51502785870636654176265592032 := by decide +kernel

end Kagome.Certificate.Packed
