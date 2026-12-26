import Kagome.Certificate.LocalTriangle

/-!
Direct comparison with the local spin expression. The lowering operator
removes one occupied bit and leaves both other bits fixed. Its Gram matrix
is the kinetic block of twice the local cost. The density matrix is twice
the sum of the three bond occupations.
-/

set_option autoImplicit false
namespace Kagome.Certificate.Local

abbrev Triple := Bool × Bool × Bool

def states : List Triple :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
   (true,false,false), (true,false,true), (true,true,false), (true,true,true)]

theorem states_complete : states.Nodup ∧ ∀ a b c : Bool, (a,b,c) ∈ states := by
  decide +kernel

/-- Matrix element of the sum of the three one-site lowering maps. -/
def lower (a b c : Bool) (t : Triple) : Int :=
  (if a ∧ t = (false,b,c) then 1 else 0) +
  (if b ∧ t = (a,false,c) then 1 else 0) +
  (if c ∧ t = (a,b,false) then 1 else 0)

def loweringGram (a b c x y z : Bool) : Int :=
  (states.map (fun t => lower a b c t * lower x y z t)).sum

def occupationPairs (a b c : Bool) : Int :=
  (a.toNat : Int) * b.toNat + (b.toNat : Int) * c.toNat + (c.toNat : Int) * a.toNat

set_option maxHeartbeats 4000000 in
theorem triangle_operator : ∀ a b c x y z : Bool,
    kinetic a b c x y z = loweringGram a b c x y z ∧
    density a b c x y z =
      if (a,b,c) = (x,y,z) then 2 * occupationPairs a b c else 0 := by
  decide +kernel

/-- The two ends of an occupied bridge provide exactly two copies of the
common spectator norm. Either unequal ring label makes the term zero. -/
theorem bridge_diagonal (s : Fin 3) (j k p q : Fin 64) :
    (triangle kinetic s j k true true - triangle kinetic s j k false false) * gram p q +
    gram j k * (triangle kinetic (s.val+3) p q true true -
      triangle kinetic (s.val+3) p q false false) =
    if j = k ∧ p = q then 2 * ringNorm j * ringNorm p else 0 := by
  have a : s.val < 6 := by omega
  have b : s.val + 3 < 6 := by omega
  have cancel (x y : Int) : x + y - x = y := by omega
  rw [(triangle_occupied ⟨s,a⟩ j k).1, (triangle_empty ⟨s,a⟩ j k).1,
    (triangle_occupied ⟨s.val+3,b⟩ p q).1, (triangle_empty ⟨s.val+3,b⟩ p q).1,
    cancel, cancel, gram_table, gram_table]
  by_cases u : j = k <;> by_cases v : p = q <;>
    simp [u,v,Int.mul_assoc] <;> omega

/-- The complete internal density in triangle form is precisely the
six-pair count that enters the packed diagonal ledger. -/
theorem density_blocks (j k : Fin 64) :
    ((List.range 6).map (fun s => triangle density s j k false false)).sum =
      if j = k then 2 * (Packed.pairCount j : Int) * ringNorm j else 0 := by
  rw [← cycle_density, (cycle_sides j k).2]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  exact (triangle_empty ⟨s,List.mem_range.mp hs⟩ j k).2

end Kagome.Certificate.Local
