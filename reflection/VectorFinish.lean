import Vector
import VectorLookup
set_option autoImplicit false
namespace Kagome.Certificate.Fast.Linear

theorem checkedSegment (a b u v : Nat) (inside : List Nat) (lo hi p count lengths : Nat)
    (h : vectorCheck a b u v inside lo hi p count lengths = true) :
    Segment a b u v inside lo hi p :=
  vectorSegment tableValid a b u v inside lo hi p count lengths h

#print axioms checkedSegment
end Kagome.Certificate.Fast.Linear
