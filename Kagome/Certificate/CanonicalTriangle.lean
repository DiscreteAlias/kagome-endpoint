import Kagome.Certificate.CanonicalBase
import Kagome.Certificate.CanonicalTriangleData
import Kagome.Certificate.Checks.Triangle

namespace Kagome.Certificate.Packed

theorem triangle_canonical :
    ∀ u ∈ Replay.decoded triangle, Replay.Canonical Local.sparseTables.weights u :=
  triangle_checked.canonical triangle_legal triangle_shaped

end Kagome.Certificate.Packed
