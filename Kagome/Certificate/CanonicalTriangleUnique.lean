import Kagome.Certificate.CanonicalTriangle
import Kagome.Certificate.CanonicalTriangleRoute
import Kagome.Certificate.CanonicalSource

set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
set_option Elab.async false

namespace Kagome.Certificate.Packed

theorem triangle_source : source triangle 397 = triangleKeyRouteSrc := by decide +kernel

theorem triangle_unique :
    (Replay.decoded triangle).Pairwise (fun u v => u.tokens ≠ v.tokens) :=
  unique_of_route (by decide +kernel) triangle_shaped triangle_source
    triangleKeyRoute triangle_ascending

#print axioms triangle_canonical
#print axioms triangle_unique

end Kagome.Certificate.Packed
