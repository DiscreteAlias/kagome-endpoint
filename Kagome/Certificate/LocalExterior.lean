import Kagome.Certificate.LocalSpectators
import Kagome.Certificate.LocalCrystal

/-!
Rewrite the three nontrivial exterior sums as sums of three-site occupation
matrix blocks. Keep the forward and reverse hops separate, including at
zero displacement. The diagonal bridge term and internal ring density
are accounted for separately in the packed calculation.
-/

set_option autoImplicit false
namespace Kagome.Certificate.Local

open Exterior (Focus)

theorem kinetic_blocks (j k : Fin 64) :
    Exterior.localValue .cycle j k =
      ((List.range 6).map (fun s => triangle kinetic s j k false false)).sum := by
  change (occupancy .cycle j k).h = _
  rw [← matrixElement_eq, (cycle_sides j k).1]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  exact (triangle_empty ⟨s,List.mem_range.mp hs⟩ j k).1.symm

theorem radial_block (s : Fin 6) (j k : Fin 64) :
    Exterior.localValue (.radial s) j k =
      triangle density s j k true true - triangle density s j k false false := by
  change (occupancy (.radial s) j k).p = _
  rw [← matrixElement_eq, (triangle_occupied s j k).2, (triangle_empty s j k).2]
  omega

theorem hopping_blocks (s : Fin 6) (j k : Fin 64) :
    Exterior.localValue (.create s) j k = triangle kinetic s j k true false ∧
    Exterior.localValue (.create s) j k = triangle kinetic s k j false true := by
  change (occupancy (.create s) j k).h = _ ∧ (occupancy (.create s) j k).h = _
  rw [← matrixElement_eq, (triangle_create s j k).1, (triangle_remove s k j).1]
  exact ⟨rfl,rfl⟩

/-- Both ring arguments of the cycle must be changes, and the receiving
ring in the creation term must be a change. A bridge with an unchanged
ring is allowed on either side of the density and as a source of a hop. -/
theorem omitted_blocks (s : Fin 6) (j : Fin 64) :
    Exterior.localValue .cycle 0 j = 0 ∧ Exterior.localValue .cycle j 0 = 0 ∧
    Exterior.localValue (.create s) j 0 = 0 := by
  change (occupancy .cycle 0 j).h = 0 ∧ (occupancy .cycle j 0).h = 0 ∧
    (occupancy (.create s) j 0).h = 0
  rw [← matrixElement_eq, ← matrixElement_eq, ← matrixElement_eq,
    (cycle_crystal j).1, (cycle_crystal j).2, create_crystal]
  exact ⟨rfl,rfl,rfl⟩

/-- A local matrix element times the spectator Gram factors and the two
amplitudes. The bra translated by z must agree on the anchor and exterior. -/
def aligned (z : Pos) (x y : Focus) (a : Int) : Int :=
  if y.anchor.plus z = x.anchor ∧ y.outside = x.outside then
    exteriorGram x.outside * x.coeff * y.coeff * a
  else 0

def blockPair (op : Bond) (z : Pos) (x y : Focus) : Int :=
  match op with
  | .cycle =>
    aligned z x y ((List.range 6).map
      (fun s => triangle kinetic s x.ring y.ring false false)).sum
  | .create s =>
    aligned z x y (triangle kinetic s x.ring y.ring true false) +
    aligned z y x (triangle kinetic s y.ring x.ring false true)
  | .radial s =>
    aligned z x y (triangle density s x.ring y.ring true true -
      triangle density s x.ring y.ring false false)

private theorem anchor_shift (x y z : Pos) : x.minus y = z ↔ y.plus z = x := by
  cases x; cases y; cases z
  simp only [Pos.minus, Pos.plus, Pos.mk.injEq]
  omega

private theorem reverse_shift (x y z : Pos) :
    (x.minus y).opposite = z ↔ x.plus z = y := by
  cases x; cases y; cases z
  simp only [Pos.minus, Pos.plus, Pos.opposite, Pos.mk.injEq]
  omega

theorem blockPair_eq (op : Bond) (hv : valid op) (z : Pos) (x y : Focus) :
    blockPair op z x y =
      if y.outside == x.outside then Exterior.pair op z x y else 0 := by
  cases op with
  | cycle =>
    rw [blockPair, ← kinetic_blocks]
    by_cases h : y.outside = x.outside <;>
      simp [aligned, Exterior.pair, Exterior.displaced, Exterior.deposit, factor_gram,
        anchor_shift, h]
  | radial s =>
    rw [blockPair, ← radial_block ⟨s,hv⟩]
    by_cases h : y.outside = x.outside <;>
      simp [aligned, Exterior.pair, Exterior.displaced, Exterior.deposit, factor_gram,
        anchor_shift, h]
  | create s =>
    obtain ⟨forward,reverse⟩ := hopping_blocks ⟨s,hv⟩ x.ring y.ring
    rw [blockPair, ← forward, ← reverse]
    by_cases h : y.outside = x.outside
    · have coeff :
          exteriorGram x.outside * y.coeff * x.coeff =
          exteriorGram x.outside * x.coeff * y.coeff := by
        rw [Int.mul_assoc, Int.mul_comm y.coeff, ← Int.mul_assoc]
      simp [aligned, Exterior.pair, Exterior.displaced, Exterior.deposit, factor_gram,
        anchor_shift, reverse_shift, h, coeff]
    · simp [aligned, h, Ne.symm h]

def blockSum (op : Bond) (z : Pos) (xs ys : List Focus) : Int :=
  (xs.map (fun x => (ys.map (blockPair op z x)).sum)).sum

theorem blockSum_eq (op : Bond) (hv : valid op) (z : Pos) (xs ys : List Focus) :
    blockSum op z xs ys = Exterior.bilinear op z xs ys := by
  unfold blockSum Exterior.bilinear
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  exact blockPair_eq op hv z x y

def blockKinetic (rs : List Row) (z : Pos) : Int :=
  blockSum .cycle z (Exterior.rings rs) (Exterior.rings rs)

def blockHopping (rs : List Row) (z : Pos) : Int :=
  ((List.range 6).map (fun s =>
    blockSum (.create s) z (Exterior.ends s rs) (Exterior.rings rs))).sum

def blockDensity (rs : List Row) (z : Pos) : Int :=
  ((List.range 6).map (fun s =>
    blockSum (.radial s) z (Exterior.ends s rs) (Exterior.ends s rs))).sum

theorem exterior_blocks (rs : List Row) (z : Pos) :
    blockKinetic rs z = Exterior.kinetic rs z ∧
    blockHopping rs z = Exterior.hopping rs z ∧
    blockDensity rs z = Exterior.density rs z := by
  refine ⟨blockSum_eq .cycle trivial _ _ _, ?_, ?_⟩
  · unfold blockHopping Exterior.hopping
    rw [show Exterior.sides = List.range 6 from rfl]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    exact blockSum_eq (.create s) (List.mem_range.mp hs) z _ _
  · unfold blockDensity Exterior.density
    rw [show Exterior.sides = List.range 6 from rfl]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    exact blockSum_eq (.radial s) (List.mem_range.mp hs) z _ _

/-- This implication uses a premise about the given data. The identification
of the exterior sums with the triangle blocks above is unconditional. -/
theorem exterior_formula {t : Packed.Tree} {ds : Exterior.Table} (h : Exterior.Formula t ds)
    (z : Pos) :
    blockKinetic (Replay.decoded t) z = Exterior.expected ds Columns.ringKinetic z ∧
    blockHopping (Replay.decoded t) z = Exterior.expected ds Columns.radialHopping z ∧
    blockDensity (Replay.decoded t) z = Exterior.expected ds Columns.radialDensity z := by
  obtain ⟨k,a,b⟩ := exterior_blocks (Replay.decoded t) z
  rw [k,a,b]
  exact h z


/-- On focused rows the alignment test is exactly equality of the
translated spectator words. The quotient is the per-entry scale computed
by localTerm, including when the ket has an unlisted ring. -/
theorem aligned_strip {t : Tables} (run : makeTables = .ok t) {u : Row}
    (can : Replay.Canonical t.weights u) (v : Row) (x y z : Pos) (r q : Option Token)
    (br : bridgeOnly r) (a : Int) :
    aligned z (Exterior.exterior u x r) (Exterior.exterior v y q) a =
      if y.plus z = x ∧ (strip v y q).map (Token.move z) = strip u x r then
        (u.mass / t.weights[(Exterior.exterior u x r).ring.val]!) * u.coeff * v.coeff * a
      else 0 := by
  obtain ⟨_,_,scale⟩ := exterior_scale run can x r br
  rw [aligned, scale, factor_gram]
  have eq := exterior_alignment u v x y z r q
  rw [anchor_shift] at eq
  split
  next h => rw [if_pos (eq.mp h)]; rfl
  next h => rw [if_neg (fun h' => h (eq.mpr h'))]

private theorem ring_found {us : List Token} (ord : us.Pairwise Replay.ordered)
    {t : Token} (mem : t ∈ us) (hr : t.isRing = true) :
    us.find? (Exterior.atRing t.pos) = some t := by
  induction us with
  | nil => contradiction
  | cons a us ih =>
    rw [List.pairwise_cons] at ord
    rcases List.mem_cons.mp mem with rfl | mem
    · apply List.find?_cons_of_pos
      simp [Exterior.atRing, hr]
    · have no : Exterior.atRing t.pos a = false := by
        rcases ord.1 t mem with before | ⟨_,_,large⟩
        · have ne : a.pos ≠ t.pos := by
            intro eq
            simp [Pos.before,eq] at before
          simp [Exterior.atRing,ne]
        · simp [Token.isRing] at hr
          omega
      rw [List.find?_cons, no]
      exact ih ord.2 mem

/-- A ring focus always carries the listed, nonzero label. In particular
the index reduction modulo 64 in the implementation is exact here. -/
theorem ring_focus {t : Tables} {rs : List Row}
    (can : ∀ u ∈ rs, Replay.Canonical t.weights u) {x : Focus} (h : x ∈ Exterior.rings rs) :
    ∃ u ∈ rs, ∃ a ∈ u.tokens.toList, x = Exterior.exterior u a.pos none ∧
      x.ring.val = a.label ∧ 0 < x.ring.val := by
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha,found⟩ := List.mem_filterMap.mp mem
  split at found
  next hr =>
    have hx := Option.some.inj found
    subst x
    obtain ⟨_,_,_,_,bounds,ord,_⟩ := can u hu
    have lookup := ring_found ord ha hr
    have bound : a.label < 64 := by simpa [Token.isRing] using hr
    have actual : (Exterior.exterior u a.pos none).ring.val = a.label := by
      simp [Exterior.exterior, lookup, Nat.mod_eq_of_lt bound]
    refine ⟨u,hu,a,ha,rfl,actual,?_⟩
    rw [actual]
    exact (bounds a ha).2.2.2.1
  · contradiction

def active (s : Nat) (a : Token) : Pos :=
  if s < 3 then a.pos else a.pos.plus (step (s % 3))

/-- An end focus removes exactly a bridge, never a changed ring. -/
theorem end_focus {rs : List Row} {s : Nat} {x : Focus} (h : x ∈ Exterior.ends s rs) :
    ∃ u ∈ rs, ∃ a ∈ u.tokens.toList, x = Exterior.exterior u (active s a) (some a) ∧
      a.label = 64 + s % 3 ∧ bridgeOnly (some a) := by
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha,found⟩ := List.mem_filterMap.mp mem
  split at found
  next label =>
    have eq := eq_of_beq label
    refine ⟨u,hu,a,ha,(Option.some.inj found).symm,eq,?_⟩
    intro t ht
    cases Option.some.inj ht
    simp [Token.isRing,eq]
  · contradiction

/-- Every exterior enumerated on either path has a positive central
norm and the same exact spectator quotient as the row calculation. -/
theorem focus_scale {t : Tables} (run : makeTables = .ok t) {rs : List Row}
    (can : ∀ u ∈ rs, Replay.Canonical t.weights u) {x : Focus}
    (h : x ∈ Exterior.rings rs ∨ ∃ s : Fin 6, x ∈ Exterior.ends s rs) :
    ∃ u ∈ rs, x.coeff = u.coeff ∧
      0 < t.weights[x.ring.val]! ∧ u.mass % t.weights[x.ring.val]! = 0 ∧
      u.mass / t.weights[x.ring.val]! = Exterior.factor x.outside := by
  rcases h with ring | ⟨s,ending⟩
  · obtain ⟨u,hu,a,_,rfl,_⟩ := ring_focus (t:=t) can ring
    exact ⟨u,hu,rfl,exterior_scale run (can u hu) a.pos none (by intro _ eq; contradiction)⟩
  · obtain ⟨u,hu,a,_,rfl,_,br⟩ := end_focus ending
    exact ⟨u,hu,rfl,exterior_scale run (can u hu) (active s a) (some a) br⟩


theorem focus_count {t : Tables} {rs : List Row}
    (can : ∀ u ∈ rs, Replay.Canonical t.weights u) {x : Focus}
    (h : x ∈ Exterior.rings rs ∨ ∃ s : Fin 6, x ∈ Exterior.ends s rs) :
    x.outside.countP Token.isRing ≤ 5 := by
  rcases h with ring | ⟨s,ending⟩
  · obtain ⟨u,hu,a,_,rfl,_⟩ := ring_focus (t:=t) can ring
    exact exterior_count (t:=t) (can u hu) a.pos none (by intro _ eq; contradiction)
  · obtain ⟨u,hu,a,_,rfl,_,br⟩ := end_focus ending
    exact exterior_count (t:=t) (can u hu) (active s a) (some a) br

/-- For a matched pair the coefficient in the executable is the exact
normalization of the product of spectator overlaps and the local entry.
The two sides are cross-multiplied to stay entirely in integers. -/
theorem aligned_normalization {t : Tables} {rs : List Row}
    (can : ∀ u ∈ rs, Replay.Canonical t.weights u) {x : Focus}
    (h : x ∈ Exterior.rings rs ∨ ∃ s : Fin 6, x ∈ Exterior.ends s rs)
    (q : Nat) (hq : 1 + x.outside.countP Token.isRing ≤ q) (z : Pos) (y : Focus) (a : Int) :
    6 ^ q * aligned z x y a =
      if y.anchor.plus z = x.anchor ∧ y.outside = x.outside then
        6 ^ 6 * (fullGram q x.outside * x.coeff * y.coeff * a)
      else 0 := by
  rw [aligned, ← factor_gram]
  split
  · have scale := exterior_normalization q x.outside (focus_count (t:=t) can h) hq
    simp only [← Int.mul_assoc, scale]
  · exact Int.mul_zero _

end Kagome.Certificate.Local
