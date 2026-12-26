import Kagome.Certificate.LocalSpectators

/-! A single stream records each changed ring and both ends of every
occupied bridge. Filtering the stream recovers the seven original lists. -/
set_option autoImplicit false
namespace Kagome.Certificate.Fast
open Exterior

structure Hit where
  side : Nat
  focus : Focus

def emit (r : Row) (t : Token) : List Hit :=
  if t.isRing then [⟨0, exterior r t.pos none⟩] else
  if t.label < 67 then
    [⟨t.label - 63, exterior r t.pos (some t)⟩,
     ⟨t.label - 60, exterior r (t.pos.plus (step (t.label - 64))) (some t)⟩]
  else []

def hits (r : Row) := r.tokens.toList.flatMap (emit r)
def stream (rs : List Row) := rs.flatMap hits

def select (c : Nat) (es : List Hit) : List Focus :=
  es.filterMap fun e => if e.side = c then some e.focus else none

private theorem select_flat {α : Type} (c : Nat) (ls : List α) (f : α → List Hit) :
    select c (ls.flatMap f) = ls.flatMap (fun t => select c (f t)) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    unfold select at *
    rw [List.flatMap_cons,List.filterMap_append,ih,List.flatMap_cons]

private theorem selected {α : Type} (xs : List α) (f : α → Option Focus) (g : α → List Hit)
    (c : Nat) (h : ∀ t, select c (g t) = (f t).toList) :
    select c (xs.flatMap g) = xs.filterMap f := by
  rw [select_flat]
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,h,ih,List.filterMap_cons]
    cases f t <;> rfl

theorem pick_rings (rs : List Row) : select 0 (stream rs) = rings rs := by
  rw [stream,select_flat,rings]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r _
  unfold hits
  apply selected
  intro t
  by_cases h : t.isRing = true
  · simp [emit,h,select]
  · have a : 64 ≤ t.label := by simpa [Token.isRing] using h
    have b : t.label - 63 ≠ 0 := by omega
    have d : t.label - 60 ≠ 0 := by omega
    simp only [emit,h,Bool.false_eq_true,↓reduceIte]
    split <;> simp [select,b,d]

theorem pick_ends (rs : List Row) (s : Nat) (hs : s < 6) :
    select (s+1) (stream rs) = ends s rs := by
  rw [stream,select_flat,ends]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r _
  unfold hits
  apply selected
  intro t
  by_cases h : t.isRing = true
  · have a : t.label < 64 := by simpa [Token.isRing] using h
    have b : t.label ≠ 64 + s%3 := by omega
    simp [emit,h,select,b]
  · have a : 64 ≤ t.label := by simpa [Token.isRing] using h
    by_cases u : t.label < 67
    · by_cases eq : t.label = 64 + s%3
      · have d : t.label - 64 = s%3 := by omega
        by_cases v : s < 3
        · have p : t.label - 63 = s+1 := by omega
          have q : t.label - 60 ≠ s+1 := by omega
          simp only [emit,h,u,select,List.filterMap_cons,List.filterMap_nil,p,q,v,d,
             beq_iff_eq,if_pos eq,↓reduceIte, Bool.false_eq_true]; rfl
        · have p : t.label - 63 ≠ s+1 := by omega
          have q : t.label - 60 = s+1 := by omega
          simp only [emit,h,u,select,List.filterMap_cons,List.filterMap_nil,p,q,v,d,
             beq_iff_eq,if_pos eq,↓reduceIte, Bool.false_eq_true]; rfl
      · have p : t.label - 63 ≠ s+1 := by omega
        have q : t.label - 60 ≠ s+1 := by omega
        simp [emit,h,u,select,p,q,eq]
    · have b : t.label ≠ 64 + s%3 := by omega
      simp [emit,h,u,select,b]

def sum2 {α : Type} (f : α → α → Int) (xs ys : List α) :=
  (xs.map fun x => (ys.map (f x)).sum).sum

def line (a b : Nat) (op : Bond) (z : Pos) (e u : Hit) : Int :=
  if e.side = a ∧ u.side = b ∧ u.focus.outside = e.focus.outside then
    pair op z e.focus u.focus else 0

private theorem select_sum (c : Nat) (es : List Hit) (f : Focus → Int) :
    ((select c es).map f).sum = (es.map fun e => if e.side = c then f e.focus else 0).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.side = c <;> simp [select,h] at ih ⊢ <;> exact ih

theorem line_spec (a b : Nat) (op : Bond) (z : Pos) (es : List Hit) :
    sum2 (line a b op z) es es = bilinear op z (select a es) (select b es) := by
  unfold sum2 bilinear
  rw [select_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases h : x.side = a
  · rw [if_pos h,select_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    by_cases g : y.side = b <;> simp [line,h,g]
  · have e : line a b op z x = fun _ => 0 := by funext y; simp [line,h]
    rw [if_neg h,e]
    exact (show ∀ es : List Hit, (es.map (fun _ => (0:Int))).sum = 0 by
      intro ts
      induction ts <;> simp [*]) es

end Kagome.Certificate.Fast
