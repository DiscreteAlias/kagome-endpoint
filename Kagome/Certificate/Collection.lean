import Kagome.Certificate.Packed

/-! Balanced combination keeps all proofs local to one literal batch.
A leaf stores 16 consecutive 125-bit records per large integer. -/
namespace Kagome.Certificate.Packed
inductive Tree where
  | leaf (b : Batch)
  | append (l r : Tree)

def Tree.count : Tree → Nat
  | .leaf b => b.count
  | .append l r => l.count + r.count

def Tree.D : Tree → Nat
  | .leaf b => b.D
  | .append l r => l.D + r.D

def Tree.charged : Tree → Bool
  | .leaf b => b.check
  | .append l r => l.charged && r.charged

structure Verified (t : Tree) (n d : Nat) : Prop where
  count : t.count = n
  charge : t.charged = true
  norm : t.D = d

theorem Verified.join {a b : Tree} {m n d e : Nat}
    (x : Verified a m d) (y : Verified b n e) :
    Verified (.append a b) (m+n) (d+e) := by
  constructor
  · simp only [Tree.count, x.count, y.count]
  · exact (Bool.and_eq_true _ _).mpr ⟨x.charge, y.charge⟩
  · simp only [Tree.D, x.norm, y.norm]

end Kagome.Certificate.Packed
