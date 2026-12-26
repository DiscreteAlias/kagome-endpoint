import Kagome.Certificate.CanonicalBase
import Kagome.Certificate.CanonicalMobileData
import Kagome.Certificate.Checks.Mobile

namespace Kagome.Certificate.Packed

theorem mobile_canonical :
    ∀ u ∈ Replay.decoded mobile, Replay.Canonical Local.sparseTables.weights u :=
  mobile_checked.canonical mobile_legal mobile_shaped

end Kagome.Certificate.Packed
