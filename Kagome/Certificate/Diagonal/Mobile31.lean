import Kagome.Certificate.Diagonal
import Kagome.Certificate.Data.Mobile31

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem mobile31_diag : mobile31.diag = 263653637955444894937438782240 := by decide +kernel

end Kagome.Certificate.Packed
