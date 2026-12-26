import Kagome.Certificate.FastFormula
import FastMatrix

set_option autoImplicit false
namespace Kagome.Certificate.Fast

theorem channels : Channels := by
  constructor
  · refine ⟨by decide,?_,mat_cycle⟩
    intro a b ha hb
    split
    · omega
    · split <;> omega
  · intro s
    have := s.isLt
    refine ⟨by omega,?_,mat_create s⟩
    intro a b ha hb
    split
    · omega
    · split <;> omega
  · intro s
    have := s.isLt
    refine ⟨by omega,?_,mat_radial s⟩
    intro a b ha hb
    split
    · omega
    · split <;> omega

end Kagome.Certificate.Fast
