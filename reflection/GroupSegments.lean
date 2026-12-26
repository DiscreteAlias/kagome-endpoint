import Atoms
import Groups
import Switch

/-!
The sorted destination stream consists of 256-event blocks. A segment
starts at lane a of block u and ends just before lane b of block v.
Cuts lie between whole exterior groups. They need not align with block
boundaries. Interior blocks are decoded in full.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Fast

def clip (a b u v : Nat) (inside : List Nat) : List Nat :=
  (unpack 192 (256-a) (u >>> (192*a)) ++
    decodeBlocks 192 256 inside ++ unpack 192 b v).filter (· != 0)

def cutGroups : List Nat → List Nat → List (List Nat)
  | [], xs => [xs]
  | n::ns, xs => xs.take n :: cutGroups ns (xs.drop n)

theorem flatten_cut (ns xs : List Nat) : (cutGroups ns xs).flatten = xs := by
  induction ns generalizing xs with
  | nil => simp [cutGroups]
  | cons n ns ih => rw [cutGroups,List.flatten_cons,ih,List.take_append_drop]

variable {a b c u v w lo mid hi p q : Nat} {inside tail : List Nat}

theorem clip_join (hb : b ≤ 256) :
    clip a b u v inside ++ clip b c v w tail =
    clip a c u w (inside ++ v :: tail) := by
  have e : unpack 192 b v ++ unpack 192 (256-b) (v >>> (192*b)) =
      unpack 192 256 v := by
    rw [← unpack_append,Nat.add_sub_of_le hb]
  unfold clip
  rw [← List.filter_append]
  apply congrArg (List.filter (fun x => x != 0))
  unfold decodeBlocks
  rw [List.flatMap_append,List.flatMap_cons,← e]
  simp only [List.append_assoc]

def cert (a b u v : Nat) (inside : List Nat) (lo hi p count lengths : Nat) : Bool :=
  let gs := cutGroups (unpack 8 count lengths) (clip a b u v inside)
  groupsOK lo hi gs && Nat.beq (groupEval atom gs) p

structure Segment (a b u v : Nat) (inside : List Nat) (lo hi p : Nat) : Prop where
  bounds : inBounds lo hi (clip a b u v inside)
  total : let xs := clip a b u v inside
          GoodSum (xs.length * xs.length) p (pairTotal contrib xs xs)

theorem segment (a b u v : Nat) (inside : List Nat) (lo hi p count lengths : Nat)
    (h : cert a b u v inside lo hi p count lengths = true) :
    Segment a b u v inside lo hi p := by
  simp only [cert, Bool.and_eq_true] at h
  obtain ⟨ok,e⟩ := h
  have ha := groups_bounds ok
  have ht := groups_sound (f:=atom) (g:=contrib) ok (fun x _ y _ _ => atoms x y)
  rw [Nat.eq_of_beq_eq_true e] at ht
  rw [flatten_cut] at ha ht
  exact ⟨ha,ht⟩

theorem Segment.join (l : Segment a b u v inside lo mid p)
    (r : Segment b c v w tail mid hi q)
    (hb : b ≤ 256) (hm : lo ≤ mid) (hn : mid ≤ hi) :
    Segment a c u w (inside ++ v :: tail) lo hi (p+q) := by
  have t := join_sound (mid:=mid)
    (fun x h => (l.bounds x h).2.2) (fun y h => (r.bounds y h).2.1) l.total r.total
  have bnd := l.bounds.join r.bounds hm hn
  rw [clip_join hb] at bnd t
  exact ⟨bnd,t⟩

private theorem padded (k : Nat) :
    (decodeBlocks 192 256 (List.replicate k 0)).filter (· != 0) = [] := by
  have z (n : Nat) : (unpack 192 n 0).filter (· != 0) = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [unpack] using ih
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,decodeBlocks,List.flatMap_cons,List.filter_append,z]
    exact ih

theorem Segment.finish (s : Segment 0 256 u v inside lo hi p) (k : Nat) :
    let xs := (decodeBlocks 192 256 (u::(inside ++ v::List.replicate k 0))).filter (· != 0)
    GoodSum (xs.length * xs.length) p (pairTotal contrib xs xs) := by
  have e : (decodeBlocks 192 256 (u::(inside ++ v::List.replicate k 0))).filter (· != 0) =
      clip 0 256 u v inside := by
    have t := padded k
    unfold decodeBlocks at t
    simp only [clip,decodeBlocks,List.flatMap_cons,List.flatMap_append,List.filter_append,
      Nat.sub_zero,Nat.mul_zero,Nat.shiftRight_zero,t,List.append_nil,List.append_assoc]
  dsimp only
  rw [e]
  exact s.total

end Kagome.Certificate.Fast
