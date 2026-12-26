import Kagome.Certificate.CanonicalMobile
import Kagome.Certificate.CanonicalMobileRoute
import Kagome.Certificate.CanonicalSource

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false

namespace Kagome.Certificate.Packed

theorem mobile_source : source mobile 27976 = mobileKeyRouteSrc := by decide +kernel

theorem mobile_unique :
    (Replay.decoded mobile).Pairwise (fun u v => u.tokens ≠ v.tokens) :=
  unique_of_route (by decide +kernel) mobile_shaped mobile_source
    mobileKeyRoute mobile_ascending

#print axioms mobile_canonical
#print axioms mobile_unique

end Kagome.Certificate.Packed
