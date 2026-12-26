import Kagome.Endpoint.TileSumDefs

/-! Turning the focused lists into site sums. The same bookkeeping
handles a ring and a directed end of an occupied bridge. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Tile
open Finset Certificate
open RingGeometry (key)

open Exterior (Focus exterior)
open scoped Classical
abbrev Pick := Option (Fin 6)

def takeBit (r : Pick) (t : Token) : Bool :=
  match r with
  | none => t.isRing
  | some i => t.label == 64 + i.val%3

def locus (r : Pick) (t : Token) : Pos :=
  match r with
  | none => t.pos
  | some i => Local.active i t

def dropAt (r : Pick) (z : Pos) : Option Token :=
  r.map (fun i => ⟨(key z i).1,64+(key z i).2.val⟩)

def picked (r : Pick) (w : List Token) (z : Pos) : Prop :=
  match r with
  | none => label w z ≠ 0
  | some i => key z i ∈ bridges w

def focus (r : Pick) (u : Row) (a z : Pos) : Focus :=
  exterior u (z.minus a) (dropAt r (z.minus a))

def locations (r : Pick) (u : Row) (a : Pos) : List Pos :=
  (u.tokens.toList.filter (takeBit r)).map fun t => (locus r t).plus a

def listFor (r : Pick) (rs : List Row) : List Focus :=
  match r with
  | none => Exterior.rings rs
  | some i => Exterior.ends i rs

variable {u v : Row} {a b z : Pos} {rs : List Row} {C : Finset Pos}
  {r q : Pick} {w : List Token}

theorem drop_bridge (r : Pick) (z : Pos) : Local.bridgeOnly (dropAt r z) := by
  intro t ht
  cases r with
  | none => contradiction
  | some i =>
    cases Option.some.inj ht
    simp [Token.isRing]

private theorem pos_ext {x y : Pos} (h : x.x = y.x) (k : x.y = y.y) : x = y := by
  cases x; cases y; simp_all

theorem loc_different {s t : Token} (ord : Replay.ordered s t)
    (hs : takeBit r s = true) (ht : takeBit r t = true) :
    (locus r s).plus a ≠ (locus r t).plus a := by
  intro eq
  have pos : s.pos = t.pos := by
    cases r with
    | none =>
      simp only [locus,Pos.plus,Pos.mk.injEq,add_left_inj] at eq
      exact pos_ext eq.1 eq.2
    | some i =>
      by_cases h : i.val < 3 <;>
        simp [locus,Local.active,h,Pos.plus] at eq
      all_goals exact pos_ext eq.1 eq.2
  rcases ord with before | same
  · simp [Pos.before,pos] at before
  · cases r <;> simp [takeBit,Token.isRing] at hs ht <;> omega

theorem loc_nodup (r : Pick) (a : Pos) (hu : Replay.Canonical Local.sparseTables.weights u) :
    (locations r u a).Nodup := by
  unfold locations List.Nodup
  rw [List.pairwise_map,List.pairwise_filter]
  refine List.Pairwise.imp ?_ hu.2.2.2.2.2.1
  intro s t hord hs ht
  exact loc_different hord hs ht

theorem drop_active (i : Fin 6) {t : Token} (h : t.label = 64 + i.val % 3) :
    dropAt (some i) (Local.active i t) = some t := by
  rcases t with ⟨p,j⟩
  change j = _ at h
  by_cases lo : i.val < 3 <;>
    simp [dropAt, key, Local.active, lo, ← h]
  all_goals simp [Pos.minus,Pos.plus]

theorem list_eq (r : Pick) (rs : List Row) (a : Pos) :
    listFor r rs = rs.flatMap (fun u => (locations r u a).map (focus r u a)) := by
  have sub (z : Pos) : (z.plus a).minus a = z := by cases z; simp [Pos.minus,Pos.plus]
  cases r with
  | none =>
    unfold listFor Exterior.rings
    apply congrArg (fun f => rs.flatMap f)
    funext u
    simp only [locations,List.map_map]
    generalize u.tokens.toList = ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.filterMap_cons,List.filter_cons,ih]
      cases h : t.isRing <;> simp [takeBit,h,locus,focus,sub,dropAt]
  | some i =>
    unfold listFor Exterior.ends
    apply congrArg (fun f => rs.flatMap f)
    funext u
    simp only [locations,List.map_map]
    generalize u.tokens.toList = ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.filterMap_cons,List.filter_cons,ih]
      by_cases h : t.label = 64 + i.val % 3
      · simp [takeBit,h,locus,focus,sub,drop_active i h]
        rfl
      · simp [takeBit,h]

theorem end_iff (i : Fin 6) (t : Token) (a z : Pos) :
    t.label = 64 + i.val % 3 ∧ (Local.active i t).plus a = z ↔
      Token.move a t = ⟨(key z i).1,64+(key z i).2.val⟩ := by
  cases z
  by_cases lo : i.val < 3 <;>
    simp only [Token.move,key,Local.active,lo,↓reduceIte,Token.mk.injEq,Pos.plus,
      Pos.minus,Pos.mk.injEq] <;> omega

theorem loc_iff (hu : Replay.Canonical Local.sparseTables.weights u) :
    z ∈ locations r u a ↔ picked r (word u a) z := by
  rw [locations,List.mem_map]
  simp only [List.mem_filter]
  cases r with
  | none =>
    change _ ↔ label (word u a) z ≠ 0
    constructor
    · rintro ⟨t,⟨mt,hr⟩,rfl⟩
      have moved : Token.move a t ∈ word u a := by
        rw [word,translate,Array.toList_map]
        exact List.mem_map.mpr ⟨t,mt,rfl⟩
      have good := good_word (a:=a) hu
      have ht := (good.1 _ moved).1
      have hlt : (Token.move a t).label < 64 := by
        change t.label < 64
        simpa [takeBit,Token.isRing] using hr
      exact (label_of_mem good.2 moved hlt).trans_ne (by omega)
    · intro hz
      have m := mem_of_label hz
      rw [word,translate,Array.toList_map] at m
      obtain ⟨t,mt,eq⟩ := List.mem_map.mp m
      refine ⟨t,⟨mt,?_⟩,congrArg Token.pos eq⟩
      have he := congrArg Token.label eq
      change t.label = label (u.tokens.toList.map (Token.move a)) z at he
      simp [takeBit,Token.isRing,he,label_lt]
  | some i =>
    change _ ↔ key z i ∈ bridges (word u a)
    rw [mem_bridges]
    conv_rhs => rw [word,translate,Array.toList_map,List.mem_map]
    simp only [takeBit,beq_iff_eq,locus,← end_iff,and_assoc]

theorem loc_subset (ha : Fits C rs a) (mu : u ∈ rs)
    (hu : Replay.Canonical Local.sparseTables.weights u) :
    (locations r u a).toFinset ⊆ C := by
  intro z hz
  have h := (loc_iff hu).mp (List.mem_toFinset.mp hz)
  cases r with
  | none => exact (ha u mu).1 _ (mem_of_label h)
  | some i =>
    change key z i ∈ bridges (word u a) at h
    by_cases lo : i.val < 3
    · have h₁ := (ha u mu).1 _ (mem_bridges.mp h)
      simpa only [key,lo,↓reduceIte] using h₁
    · have h₂ := (ha u mu).2 _ h
      simpa [key,lo,Pos.minus,Pos.plus] using h₂

private theorem sumflat {α : Type} (xs : List α) (f : α → List ℤ) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs <;> simp_all

theorem sum_picks (r : Pick) (f : Focus → ℤ)
    (can : ∀ u ∈ rs, Replay.Canonical Local.sparseTables.weights u) (ha : Fits C rs a) :
    ((listFor r rs).map f).sum =
    (rs.map fun u => ∑ z ∈ C, if picked r (word u a) z then f (focus r u a z) else 0).sum := by
  rw [list_eq r rs a,List.map_flatMap,sumflat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u mu
  have hu := can _ mu
  simp only [List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (loc_nodup r a hu),← sum_filter]
  have eq : (locations r u a).toFinset = C.filter (picked r (word u a)) := by
    ext z
    rw [mem_filter]
    exact ⟨fun h => ⟨loc_subset ha mu hu h,(loc_iff hu).mp (List.mem_toFinset.mp h)⟩,
      fun h => List.mem_toFinset.mpr ((loc_iff hu).mpr h.2)⟩
  rw [eq]

end Kagome.Endpoint.Tile
