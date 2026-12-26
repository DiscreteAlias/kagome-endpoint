import Kagome.Certificate.LocalBuild
import Kagome.Certificate.Exterior

/-!
The common exterior of two focused words carries precisely the product
of their unchanged Gram factors. For a canonical row the weight in the
exterior calculation is also the exact integer quotient in localTerm.
-/

set_option autoImplicit false

namespace Kagome.Certificate.Local

open Exterior

private def prod : List Token → Int
  | [] => 1
  | t :: ts => if t.isRing then ringNorm t.label * prod ts else prod ts

private def labels (ts : List Token) :=
  ts.filterMap fun u => if u.isRing then some u.label else none

private theorem label_length (ts : List Token) :
    (labels ts).length = ts.countP Token.isRing := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold labels at *
    cases ht : t.isRing <;> simp [ht, ih]

private theorem label_prod (ts : List Token) (a : Int) :
    (labels ts).foldl (fun v j => v * ringNorm j) a = a * prod ts := by
  induction ts generalizing a with
  | nil => simp [prod, labels]
  | cons t ts ih =>
    unfold labels at *
    cases ht : t.isRing <;> simp [prod, ht, ih, Int.mul_assoc]

theorem factor_formula (ts : List Token) :
    factor ts = 6 ^ (5 - ts.countP Token.isRing) * prod ts := by
  change 6 ^ (5 - (labels ts).length) *
      (labels ts).foldl (fun v j => v * ringNorm j) 1 = _
  rw [label_length, label_prod, Int.one_mul]

private theorem prod_weights {t : Tables} (run : makeTables = .ok t)
    (ts : List Token) (a : Int) :
    ts.foldl (fun v u => if u.isRing then v * t.weights[u.label]! else v) a = a * prod ts := by
  induction ts generalizing a with
  | nil => simp [prod]
  | cons u us ih =>
    by_cases hu : u.isRing = true
    · have hb : u.label < 64 := by simpa [Token.isRing] using hu
      have w : weight u.label = ringNorm u.label := weight_eq_norm ⟨_,hb⟩
      rw [List.foldl_cons, if_pos hu, weights_eq run _ hb, w, ih, prod, if_pos hu, Int.mul_assoc]
    · rw [List.foldl_cons, if_neg hu, ih, prod, if_neg hu]

private theorem word_mass {t : Tables} (run : makeTables = .ok t) (ts : Word) :
    wordMass t.weights ts = 6 ^ (6 - ts.toList.countP Token.isRing) * prod ts.toList := by
  rw [wordMass, ← Array.foldl_toList, prod_weights run, Array.countP_toList, Int.one_mul]

private def rest (z : Pos) (r : Option Token) (ts : List Token) :=
  ts.filterMap fun u =>
    if atRing z u || some u == r then none
    else some (Token.mk (u.pos.minus z) u.label)

private def changeCount : Option Token → Nat
  | none => 0
  | some _ => 1

private def changeWeight : Option Token → Int
  | none => 1
  | some u => ringNorm u.label

/-- Removal may suppress a bridge, never a second ring. -/
def bridgeOnly (r : Option Token) : Prop := ∀ u, r = some u → u.isRing = false

private theorem unique_ring {z : Pos} {t : Token} {us : List Token}
    (first : atRing z t = true) (before : ∀ u ∈ us, Replay.ordered t u) :
    us.find? (atRing z) = none := by
  apply List.find?_eq_none.mpr
  intro u hu h
  simp [atRing, Token.isRing] at first h
  rcases before u hu with earlier | ⟨_,_,large⟩
  · simp [Pos.before, first.1, h.1] at earlier
  · omega

private theorem split_factors (z : Pos) (r : Option Token) (br : bridgeOnly r)
    (ts : List Token) (ord : ts.Pairwise Replay.ordered) :
    ts.countP Token.isRing = (rest z r ts).countP Token.isRing +
      changeCount (ts.find? (atRing z)) ∧
    prod ts = prod (rest z r ts) * changeWeight (ts.find? (atRing z)) := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [List.pairwise_cons] at ord
    obtain ⟨ic,ip⟩ := ih ord.2
    rw [List.countP_cons, prod, List.find?_cons, ic, ip]
    unfold rest at *
    rw [List.filterMap_cons]
    cases here : atRing z t with
    | true =>
      have hr : t.isRing = true := by
        simp [atRing] at here
        exact here.2
      have none := unique_ring here ord.1
      simp [hr, none, changeCount, changeWeight, Int.mul_comm]
    | false =>
      cases drop : (some t == r) with
      | true =>
        have notRing := br t (eq_of_beq drop).symm
        simp [notRing]
      | false =>
        have h : (Token.mk (t.pos.minus z) t.label).isRing = t.isRing := rfl
        simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.countP_cons, prod, h]
        cases ht : t.isRing <;> simp [Int.mul_assoc] <;> omega

/-- In particular, this also covers an unchanged central ring. One power
of six is then removed from the background in place of a listed norm. -/
theorem exterior_mass {t : Tables} (run : makeTables = .ok t) {u : Row}
    (can : Replay.Canonical t.weights u) (z : Pos) (r : Option Token) (br : bridgeOnly r) :
    u.mass = weight (exterior u z r).ring * factor (exterior u z r).outside := by
  obtain ⟨_,_,_,_,_,ord,small,mass⟩ := can
  have atMost : u.tokens.toList.countP Token.isRing ≤ 5 := by simpa using small
  obtain ⟨count, product⟩ := split_factors z r br u.tokens.toList ord
  rw [mass, word_mass run, factor_formula]
  change _ = weight _ * (6 ^ (5 - (rest z r u.tokens.toList).countP Token.isRing) *
    prod (rest z r u.tokens.toList))
  cases h : u.tokens.toList.find? (atRing z) with
  | none =>
    have ring : (exterior u z r).ring.val = 0 := by simp [exterior, h]
    simp only [h, changeCount, Nat.add_zero] at count
    simp only [h, changeWeight, Int.mul_one] at product
    have exponent : 6 - u.tokens.toList.countP Token.isRing =
        1 + (5 - (rest z r u.tokens.toList).countP Token.isRing) := by omega
    rw [ring, crystal_weight, exponent, Int.pow_add, show (6 : Int) ^ 1 = 6 by rfl, product, Int.mul_assoc]
  | some x =>
    have flag : atRing z x = true := List.find?_some h
    simp [atRing, Token.isRing] at flag
    have ring : (exterior u z r).ring.val = x.label := by
      simp [exterior, h, Nat.mod_eq_of_lt flag.2]
    simp only [h, changeCount] at count
    simp only [h, changeWeight] at product
    have exponent : 6 - u.tokens.toList.countP Token.isRing =
        5 - (rest z r u.tokens.toList).countP Token.isRing := by omega
    rw [ring, show weight x.label = ringNorm x.label from weight_eq_norm ⟨_,flag.2⟩,
      exponent, product, ← Int.mul_assoc, Int.mul_comm _ (ringNorm x.label)]

theorem exterior_scale {t : Tables} (run : makeTables = .ok t) {u : Row}
    (can : Replay.Canonical t.weights u) (z : Pos) (r : Option Token) (br : bridgeOnly r) :
    let x := exterior u z r
    let w := t.weights[x.ring.val]!
    0 < w ∧ u.mass % w = 0 ∧ u.mass / w = factor x.outside := by
  dsimp only
  rw [weights_eq run _ (exterior u z r).ring.isLt, exterior_mass run can z r br]
  have p := weight_positive (exterior u z r).ring
  exact ⟨p, Int.mul_emod_right _ _, Int.mul_ediv_cancel_left _ (Int.ne_of_gt p)⟩


/-- Overlap of identical exterior assignments. A bridge bit contributes
one and every unchanged, unlisted ring supplies a factor of six. -/
def exteriorGram (ts : List Token) : Int :=
  6 ^ (5 - ts.countP Token.isRing) *
    ts.foldr (fun t v => if t.isRing then gram t.label t.label * v else v) 1

theorem factor_gram (ts : List Token) : factor ts = exteriorGram ts := by
  rw [factor_formula, exteriorGram]
  apply congrArg (fun v : Int => 6 ^ (5 - ts.countP Token.isRing) * v)
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [prod, List.foldr_cons, ih]
    cases h : t.isRing with
    | false => rfl
    | true =>
      have ht : t.label < 64 := by simpa [Token.isRing] using h
      simp only [gram_eq, ↓reduceIte, show weight t.label = ringNorm t.label from weight_eq_norm ⟨_,ht⟩]

/-- All spectators in the original coordinates, before anchoring. -/
def strip (u : Row) (z : Pos) (r : Option Token) : List Token :=
  u.tokens.toList.filter fun t => !(atRing z t || some t == r)

private theorem anchor_strip (u : Row) (z : Pos) (r : Option Token) :
    (exterior u z r).outside = (strip u z r).map (Token.move z.opposite) := by
  change rest z r u.tokens.toList = _
  unfold strip rest
  generalize u.tokens.toList = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filter_cons, List.filterMap_cons, ih]
    cases hd : (atRing z t || some t == r) <;>
      simp [Token.move, Pos.plus, Pos.opposite, Pos.minus, Int.sub_eq_add_neg]

private theorem move_cancel (x y : Pos) (t : Token) :
    Token.move x (Token.move y.opposite t) = Token.move (x.minus y) t := by
  simp only [Token.move, Pos.opposite, Pos.minus, Pos.plus, Token.mk.injEq, Pos.mk.injEq, and_true]
  omega

private theorem move_inverse (x : Pos) (ts : List Token) :
    (ts.map (Token.move x.opposite)).map (Token.move x) = ts := by
  rw [List.map_map]
  have h : Token.move x ∘ Token.move x.opposite = id := by
    funext t
    simp only [Function.comp, move_cancel]
    simp [Token.move, Pos.plus, Pos.minus]
  rw [h, List.map_id]

/-- The two equality tests in a focused pair amount to exact agreement of
every spectator after translating the bra by the prescribed displacement. -/
theorem exterior_alignment (u v : Row) (x y d : Pos) (r q : Option Token) :
    (x.minus y = d ∧ (exterior v y q).outside = (exterior u x r).outside) ↔
      (y.plus d = x ∧ (strip v y q).map (Token.move d) = strip u x r) := by
  rw [anchor_strip, anchor_strip]
  constructor
  · rintro ⟨rfl, eq⟩
    constructor
    · cases x; simp only [Pos.plus, Pos.minus, Pos.mk.injEq]; omega
    · rw [← move_inverse x (strip u x r), ← eq, List.map_map]
      apply List.map_congr_left
      intro t _
      exact (move_cancel x y t).symm
  · rintro ⟨rfl, eq⟩
    constructor
    · cases d; simp only [Pos.plus, Pos.minus, Pos.mk.injEq]; omega
    · rw [← eq, List.map_map]
      apply List.map_congr_left
      intro t _
      simp only [Function.comp, Token.move, Pos.opposite, Pos.plus, Token.mk.injEq, Pos.mk.injEq, and_true]
      omega


theorem exterior_count {t : Tables} {u : Row} (can : Replay.Canonical t.weights u)
    (z : Pos) (r : Option Token) (br : bridgeOnly r) :
    (exterior u z r).outside.countP Token.isRing ≤ 5 := by
  obtain ⟨_,_,_,_,_,ord,small,_⟩ := can
  have bound : u.tokens.toList.countP Token.isRing ≤ 5 := by simpa using small
  have h := (split_factors z r br u.tokens.toList ord).1
  change (rest z r u.tokens.toList).countP Token.isRing ≤ 5
  omega

/-- Product of all spectator overlaps with q rings in total. The central
ring is excluded, as are its bridge spin and any other bridge spins,
whose equal-state overlaps are one. -/
def fullGram (q : Nat) (ts : List Token) : Int :=
  6 ^ (q - 1 - ts.countP Token.isRing) *
    ts.foldr (fun t v => if t.isRing then gram t.label t.label * v else v) 1

/-- Removing the crystal norm 6^q and multiplying by 6^6 gives the
integer exterior factor exactly. The only size restriction is room for
the central ring and the listed spectators. -/
theorem exterior_normalization (q : Nat) (ts : List Token) (hs : ts.countP Token.isRing ≤ 5)
    (hq : 1 + ts.countP Token.isRing ≤ q) :
    6 ^ q * factor ts = 6 ^ 6 * fullGram q ts := by
  have exponents : q + (5 - ts.countP Token.isRing) =
      6 + (q - 1 - ts.countP Token.isRing) := by omega
  rw [factor_gram, exteriorGram, fullGram, ← Int.mul_assoc, ← Int.mul_assoc,
    ← Int.pow_add, ← Int.pow_add, exponents]

end Kagome.Certificate.Local
