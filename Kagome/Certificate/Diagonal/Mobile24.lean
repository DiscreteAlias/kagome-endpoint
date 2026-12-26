import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile24

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile24_diag : mobile24.diag = 372557088208011720335597627640 := by decide +kernel

end Kagome.Certificate.Packed
