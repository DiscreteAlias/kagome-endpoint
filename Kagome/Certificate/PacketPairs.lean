import Kagome.Certificate.ColumnProof

/-!
Link the contraction to ordered pairs of all packet anchors.
Works at every packet size, including a packet shorter than a shift.
-/
set_option autoImplicit false

namespace Kagome.Certificate
open Packed Packet Exterior

def fromPairs (f : Columns → Int) (k : Nat) (t : Tree) : Int :=
  ((anchors k).map fun a =>
    ((anchors k).map fun b => f (direct t (b.minus a))).sum).sum

private theorem diff_iff (a b z : Pos) : b.minus a = z ↔ b = a.plus z := by
  cases a
  cases b
  cases z
  simp only [Pos.minus,Pos.plus,Pos.mk.injEq]
  omega

private theorem indicatorSum (ys : List Pos) (h : ys.Nodup) (z : Pos) (v : Int) :
    (ys.map fun y => if y = z then v else 0).sum =
      if z ∈ ys then v else 0 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy,hys⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons,ih hys]
    by_cases r : y = z
    · subst z
      simp [hy]
    · simp [r,Ne.symm r]

private theorem sumPair (ys : List Pos) (f g : Pos → Int) :
    (ys.map fun y => f y + g y).sum = (ys.map f).sum + (ys.map g).sum := by
  induction ys with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem absent (ds : Table) (z : Pos) (h : z ∉ support ds) : entryAt ds z = {} := by
  unfold entryAt
  cases he : ds.find? (fun e => e.1 == z) with
  | none => rfl
  | some u =>
    have hu := List.find?_some (p:= fun e : Pos × Columns => e.1 == z) he
    exact False.elim (h (List.mem_map.mpr ⟨u,List.mem_of_find?_eq_some he,eq_of_beq hu⟩))

private theorem sumAt (f : Columns → Int) (hf : f {} = 0) (ys : List Pos) (hy : ys.Nodup)
    (a : Pos) (ds : Table) (hd : (support ds).Nodup) :
    (ys.map fun y => f (entryAt ds (y.minus a))).sum =
      (ds.map fun e => if a.plus e.1 ∈ ys then f e.2 else 0).sum := by
  induction ds with
  | nil =>
    simp [entryAt,hf]
    clear hy
    induction ys with
    | nil => rfl
    | cons y ys iy => rw [List.map_cons,List.sum_cons,iy,Int.add_zero]
  | cons e ds ih =>
    obtain ⟨ho,ht⟩ := List.nodup_cons.mp (show (e.1 :: support ds).Nodup from hd)
    have key (y : Pos) : f (entryAt (e :: ds) (y.minus a)) =
        (if y = a.plus e.1 then f e.2 else 0) + f (entryAt ds (y.minus a)) := by
      by_cases h : y.minus a = e.1
      · rw [(if_pos ((diff_iff a y e.1).mp h)),h,absent ds e.1 ho,hf]
        simp [entryAt]
      · rw [if_neg (mt (diff_iff a y e.1).mpr h)]
        simp [entryAt,Ne.symm h]
    simp only [key]
    rw [sumPair ys (fun y => if y = a.plus e.1 then f e.2 else 0),
        indicatorSum ys hy,ih ht,List.map_cons,List.sum_cons]

/-- No sparse support or table appears in the left-hand side. -/
theorem ExactColumns.packet {s : Sheet} (h : ExactColumns s) (f : Columns → Int) (hf : f {} = 0)
    (k : Nat) : fromPairs f k s.tree = translatedSum f k s.entries := by
  unfold fromPairs translatedSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  simp only [h.values]
  rw [sumAt f hf _ (anchors_nodup k) a s.entries h.positions]
  simp only [mem_anchors]

theorem Closed.packet {s : Sheet} (h : Closed s) (f : Columns → Int) (hf : f {} = 0)
    (k : Nat) : fromPairs f k s.tree = translatedSum f k s.entries :=
  h.exactColumns.packet f hf k

end Kagome.Certificate
