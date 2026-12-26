import Kagome.Certificate.Contraction

/-!
Translation on the actual token arrays used as lookup keys.

A nonempty word can be put at the origin by moving its first token there.
For total excess one, the signed moment gives an independent way to recover
the displacement. All equalities below are for planar translations, with
the order of the array preserved.
-/

set_option autoImplicit false

namespace Kagome.Certificate

instance : LawfulBEq Pos where
  rfl := by
    intro a
    change (a.x == a.x && a.y == a.y) = true
    simp
  eq_of_beq := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    change (x == u && y == v) = true → _
    simp

instance : LawfulBEq Token where
  rfl := by
    intro a
    change (a.pos == a.pos && a.label == a.label) = true
    simp
  eq_of_beq := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    change (x == u && y == v) = true → _
    simp

def Token.move (z : Pos) (t : Token) : Token := { t with pos := t.pos.plus z }
def translate (z : Pos) (w : Word) : Word := w.map (Token.move z)

theorem before_translate (a b z : Pos) :
    (a.plus z).before (b.plus z) = a.before b := by
  apply Bool.eq_iff_iff.mpr
  simp [Pos.before, Pos.plus]

theorem translate_origin (w : Word) : translate .origin w = w := by
  have h : Token.move .origin = id := by
    funext t
    simp [Token.move, Pos.plus, Pos.origin]
  simp [translate, h]

theorem translate_comp (a b : Pos) (w : Word) :
    translate b (translate a w) = translate (a.plus b) w := by
  unfold translate
  rw [Array.map_map]
  apply Array.map_congr_left
  intro t _
  simp [Function.comp, Token.move, Pos.plus, Int.add_assoc]

theorem wordMass_translate (weights : Array Int) (z : Pos) (w : Word) :
    wordMass weights (translate z w) = wordMass weights w := by
  unfold wordMass translate
  rw [Array.countP_map, Array.foldl_map]
  rfl

def totalCharge (w : Word) : Int := (w.toList.map Token.charge).sum

def moment (w : Word) : Pos :=
  ⟨(w.toList.map (fun t => t.charge * t.pos.x)).sum,
   (w.toList.map (fun t => t.charge * t.pos.y)).sum⟩

theorem charge_translate (z : Pos) (w : Word) :
    totalCharge (translate z w) = totalCharge w := by
  unfold totalCharge translate
  rw [Array.toList_map, List.map_map]
  rfl

theorem nonempty_of_charge {w : Word} (hw : totalCharge w = 1) : 0 < w.size := by
  apply Array.size_pos_iff.mpr
  intro h
  simp [h, totalCharge] at hw

private theorem translate_coordinate (z : Pos) (p : Pos → Int)
    (hp : ∀ a : Pos, p (a.plus z) = p a + p z) (ts : List Token) :
    ((ts.map (Token.move z)).map (fun t => t.charge * p t.pos)).sum =
    (ts.map (fun t => t.charge * p t.pos)).sum + (ts.map Token.charge).sum * p z := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hc : (Token.move z t).charge = t.charge := rfl
    have hx : (Token.move z t).pos = t.pos.plus z := rfl
    simp only [List.map_cons, List.sum_cons, ih, hc, hx, hp, Int.mul_add, Int.add_mul]
    omega

theorem moment_translate (z : Pos) (w : Word) :
    moment (translate z w) =
      (moment w).plus ⟨totalCharge w * z.x, totalCharge w * z.y⟩ := by
  unfold moment totalCharge Pos.plus translate
  rw [Array.toList_map]
  apply Pos.mk.injEq _ _ _ _ |>.mpr
  exact ⟨translate_coordinate z Pos.x (fun _ => rfl) w.toList,
    translate_coordinate z Pos.y (fun _ => rfl) w.toList⟩

theorem moment_one {w : Word} (hw : totalCharge w = 1) (z : Pos) :
    moment (translate z w) = (moment w).plus z := by
  rw [moment_translate, hw]
  simp

/-- A matching translated bra determines its displacement uniquely. -/
theorem displacement_eq {u v : Word} {z : Pos}
    (hu : totalCharge u = 1) (hz : translate z u = v) :
    z = (moment v).minus (moment u) := by
  rw [← hz, moment_one hu]
  cases z
  simp only [Pos.plus, Pos.minus, Pos.mk.injEq]
  omega

theorem translate_free {w : Word} {z : Pos}
    (hw : totalCharge w = 1) (hz : translate z w = w) : z = .origin := by
  rw [displacement_eq hw hz]
  simp [Pos.minus, Pos.origin]

theorem unique_translation {w : Word} {z a : Pos}
    (hw : totalCharge w = 1) (h : translate z w = translate a w) : z = a :=
  (displacement_eq hw h).trans (displacement_eq (z := a) hw rfl).symm

theorem reanchor_eq (w : Word) :
    reanchor w = (w[0]!.pos, translate w[0]!.pos.opposite w) := by
  unfold reanchor
  dsimp only
  split
  next h =>
    have hz : Pos.origin.opposite = .origin := rfl
    rw [eq_of_beq h, hz, translate_origin]
  next =>
    simp [translate, Token.move, Pos.plus, Pos.minus, Pos.opposite, Int.sub_eq_add_neg]

/-- The exact implementation recovers both the shift and the word. -/
theorem reanchor_recover (w : Word) :
    translate (reanchor w).1 (reanchor w).2 = w := by
  rw [reanchor_eq]
  dsimp only
  rw [translate_comp]
  have h (z : Pos) : z.opposite.plus z = .origin := by
    simp only [Pos.opposite, Pos.plus, Pos.origin, Pos.mk.injEq]
    omega
  rw [h, translate_origin]

theorem reanchor_translate {w : Word} (hw : 0 < w.size) (z : Pos) :
    reanchor (translate z w) = ((reanchor w).1.plus z, (reanchor w).2) := by
  have hn : 0 < (translate z w).size := by simpa [translate] using hw
  have head : (translate z w)[0]!.pos = w[0]!.pos.plus z := by
    rw [getElem!_pos (translate z w) 0 hn, getElem!_pos w 0 hw]
    simp [translate, Token.move]
  rw [reanchor_eq, reanchor_eq, head, translate_comp]
  have h (a : Pos) : z.plus (a.plus z).opposite = a.opposite := by
    simp only [Pos.plus, Pos.opposite, Pos.mk.injEq]
    omega
  rw [h]

/-- Equality of the actual lookup keys is exactly translation equivalence. -/
theorem reanchor_key_iff {u v : Word} (hu : 0 < u.size) :
    (reanchor u).2 = (reanchor v).2 ↔ ∃ z, translate z u = v := by
  constructor
  · intro eq
    refine ⟨u[0]!.pos.opposite.plus (reanchor v).1, ?_⟩
    rw [← translate_comp]
    have key : translate u[0]!.pos.opposite u = (reanchor u).2 := by rw [reanchor_eq]
    rw [key, eq, reanchor_recover]
  · rintro ⟨z, rfl⟩
    rw [reanchor_translate hu z]

/-- The displacement used in the finite-packet energy agrees with the
signed first-moment calculation for every successful one-excess match. -/
theorem reanchor_moment {u v : Word} (hu : totalCharge u = 1)
    (hit : (reanchor v).2 = u) : (reanchor v).1 = (moment v).minus (moment u) := by
  apply displacement_eq hu
  rw [← hit, reanchor_recover]

/-- If the representative starts at the origin, inserting it into an empty
index makes exactly its translates match. The hash comparison uses full
word equality, including every label and signed coordinate. -/
theorem lookup_singleton_iff {u v : Word} (c : Int)
    (hu : totalCharge u = 1) (h0 : u[0]!.pos = .origin) :
    ((∅ : Index).insert u c)[(reanchor v).2]? = some c ↔
    ∃ z, translate z u = v := by
  have h : (reanchor u).2 = u := by simp [reanchor, h0]
  rw [← reanchor_key_iff (nonempty_of_charge hu), h]
  simp [Std.HashMap.getElem?_insert]

/-- The index update in `load`, on the path where its duplicate check
succeeds. -/
def indexStep (m : Index) (r : Row) : Index := (m.containsThenInsert r.tokens r.coeff).2

private theorem lookup_fold (key : Word) (c : Int) (rows : List Row) (m : Index)
    (distinct : rows.Pairwise (fun r s => r.tokens ≠ s.tokens))
    (fresh : ∀ r ∈ rows, m[r.tokens]? = none) :
    (rows.foldl indexStep m)[key]? = some c ↔
      m[key]? = some c ∨ ∃ r ∈ rows, r.tokens = key ∧ r.coeff = c := by
  induction rows generalizing m with
  | nil => simp
  | cons r rows ih =>
    obtain ⟨disjoint, tail⟩ := List.pairwise_cons.mp distinct
    have fresh' : ∀ s ∈ rows, (indexStep m r)[s.tokens]? = none := by
      intro s hs
      simp [indexStep, Std.HashMap.containsThenInsert_snd, Std.HashMap.getElem?_insert,
        disjoint s hs, fresh s (List.mem_cons_of_mem _ hs)]
    rw [List.foldl_cons, ih _ tail fresh']
    by_cases eq : r.tokens = key
    · subst key
      simp [indexStep, Std.HashMap.containsThenInsert_snd,
        fresh r (List.mem_cons_self ..)]
    · simp [indexStep, Std.HashMap.containsThenInsert_snd, Std.HashMap.getElem?_insert, eq]

/-- For any complete list of distinct, canonical, one-excess rows, the
index lookup returns precisely the coefficient of a matching translate.
These hypotheses are on the parsed rows. No assumptions on the hash
values or absence of hash collisions are needed. -/
theorem lookup_rows_iff (v : Word) (c : Int) (rows : List Row)
    (distinct : rows.Pairwise (fun r s => r.tokens ≠ s.tokens))
    (canonical : ∀ r ∈ rows, totalCharge r.tokens = 1 ∧ r.tokens[0]!.pos = .origin) :
    (rows.foldl indexStep (∅ : Index))[(reanchor v).2]? = some c ↔
      ∃ r ∈ rows, r.coeff = c ∧ ∃ z, translate z r.tokens = v := by
  rw [lookup_fold _ _ _ _ distinct (by simp)]
  simp only [Std.HashMap.getElem?_empty, reduceCtorEq, false_or]
  have key (r : Row) (hr : r ∈ rows) :
      r.tokens = (reanchor v).2 ↔ ∃ z, translate z r.tokens = v := by
    obtain ⟨hc, ha⟩ := canonical r hr
    have h : (reanchor r.tokens).2 = r.tokens := by simp [reanchor, ha]
    rw [← reanchor_key_iff (nonempty_of_charge hc), h]
  constructor
  · rintro ⟨r, hr, hit, coeff⟩
    exact ⟨r, hr, coeff, (key r hr).mp hit⟩
  · rintro ⟨r, hr, coeff, hit⟩
    exact ⟨r, hr, (key r hr).mpr hit, coeff⟩

end Kagome.Certificate
