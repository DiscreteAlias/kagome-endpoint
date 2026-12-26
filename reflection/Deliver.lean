import GroupSegments

/-! Keep the decoded list abstract while replacing a decomposition and its total.
In particular, unification never needs to run the quadratic pair sum. -/
set_option autoImplicit false
namespace Kagome.Certificate.Fast

theorem Segment.deliver {u v lo hi p : Nat} {inside : List Nat}
    (s : Segment 0 256 u v inside lo hi p) (k : Nat) (dst : List Nat) (total : Nat)
    (blocks : dst = u :: (inside ++ v :: List.replicate k 0)) (amount : total = p) :
    let xs := (decodeBlocks 192 256 dst).filter (· != 0)
    GoodSum (xs.length * xs.length) total (pairTotal contrib xs xs) := by
  subst dst
  subst total
  exact s.finish k

#print axioms Segment.deliver
end Kagome.Certificate.Fast
