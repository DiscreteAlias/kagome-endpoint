import Kagome.Certificate.CanonicalShape
import Kagome.Certificate.Semantics

/-!
Two byte lookup tables avoid branching on each label. An empty slot
must have zero location. Its upper and lower scores are then both 180.
-/
set_option autoImplicit false

namespace Kagome.Certificate.Packed

private def byte (table j : Nat) := Nat.land (Nat.shiftRight table (Nat.mul 8 j)) 255
private def lowByte : Nat → Nat := byte 0x403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4
private def highByte : Nat → Nat := byte 0x41403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040302010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101b4

private theorem byte_table : ∀ j : Fin 128,
    lowByte j.val = (if j.val = 0 then 180 else j.val-63) ∧
    highByte j.val = (if j.val = 0 then 180 else j.val-63+1) := by decide +kernel

private def lo (w i : Nat) := Nat.add (Nat.mul 4 (location w i)) (lowByte (label w i))
private def hi (w i : Nat) := Nat.add (Nat.mul 4 (location w i)) (highByte (label w i))

private theorem exact_slot {w i : Nat} (limit : hi w i ≤ 180) :
    lo w i = lower w i ∧ hi w i = upper w i ∧ lo w i ≤ hi w i := by
  have tab := byte_table ⟨_,label_lt w i⟩
  dsimp only at tab
  simp only [lo,hi,upper,lower,rank,Bool.cond_eq_ite,Nat.beq_eq,
    Nat.add_eq,Nat.sub_eq,Nat.mul_eq,tab] at limit ⊢
  by_cases hz : label w i = 0
  · simp [hz] at limit ⊢
    all_goals omega
  · simp [hz] at limit ⊢
    all_goals omega

private def gap (w i j : Nat) := Nat.sub (hi w i) (lo w j)
private def check (w : Nat) :=
  Nat.beq (location w 0) 4 &&
  Nat.beq
   (Nat.add
    (Nat.add (Nat.add (Nat.sub 1 (mag w)) (Nat.sub (mag w) 1000000))
      (Nat.add (Nat.sub 1 (label w 0)) (Nat.sub (hi w 7) 180)))
    (Nat.add
      (Nat.add (Nat.add (gap w 0 1) (gap w 1 2)) (Nat.add (gap w 2 3) (gap w 3 4)))
      (Nat.add (Nat.add (gap w 4 5) (gap w 5 6)) (gap w 6 7)))) 0

private theorem check_sound {w : Nat} (h : check w = true) : shape w = true := by
  simp only [check, gap, Bool.and_eq_true,Nat.beq_eq,Nat.add_eq,Nat.sub_eq,
    Nat.add_eq_zero, Nat.sub_eq_zero_iff_le] at h
  obtain ⟨origin, ⟨⟨a,b⟩,c,end7⟩,⟨⟨e0,e1⟩,e2,e3⟩,⟨e4,e5⟩,e6⟩ := h
  obtain ⟨l7,u7,d7⟩ := exact_slot end7
  have end6 := Nat.le_trans e6 (Nat.le_trans d7 end7)
  obtain ⟨l6,u6,d6⟩ := exact_slot end6
  have end5 := Nat.le_trans e5 (Nat.le_trans d6 end6)
  obtain ⟨l5,u5,d5⟩ := exact_slot end5
  have end4 := Nat.le_trans e4 (Nat.le_trans d5 end5)
  obtain ⟨l4,u4,d4⟩ := exact_slot end4
  have end3 := Nat.le_trans e3 (Nat.le_trans d4 end4)
  obtain ⟨l3,u3,d3⟩ := exact_slot end3
  have end2 := Nat.le_trans e2 (Nat.le_trans d3 end3)
  obtain ⟨l2,u2,d2⟩ := exact_slot end2
  have end1 := Nat.le_trans e1 (Nat.le_trans d2 end2)
  obtain ⟨l1,u1,d1⟩ := exact_slot end1
  have end0 := Nat.le_trans e0 (Nat.le_trans d1 end1)
  have u0 := (exact_slot end0).2.1
  simp only [shape, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
    ← u0,← l1,← u1,← l2,← u2,← l3,← u3,← l4,← u4,← l5,← u5,← l6,← u6,← l7,← u7]
  exact ⟨a,b,c,origin,e0,e1,e2,e3,e4,e5,e6,end7⟩

private def fullQuick : List Nat → Bool
  | [] => true
  | p::ps => blockOK check 16 p && fullQuick ps

def Tree.quick : Tree → Bool
  | .leaf b => fullQuick b.words && blockOK check b.leftover b.last
  | .append a b => a.quick && b.quick

private theorem block_sound {n p : Nat} (h : blockOK check n p = true) :
    blockOK shape n p = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [blockOK,Bool.and_eq_true] at h ⊢
    exact ⟨check_sound h.1,ih h.2⟩

private theorem full_sound {xs : List Nat} (h : fullQuick xs = true) :
    fullShape xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [fullQuick,Bool.and_eq_true] at h
    rw [fullShape,Bool.and_eq_true]
    exact ⟨block_sound h.1,ih h.2⟩

theorem quick_sound {t : Tree} (h : t.quick = true) : t.shaped = true := by
  induction t with
  | leaf b =>
    rw [Tree.quick,Bool.and_eq_true] at h
    rw [Tree.shaped,Bool.and_eq_true]
    exact ⟨full_sound h.1,block_sound h.2⟩
  | append a b ha hb =>
    rw [Tree.quick,Bool.and_eq_true] at h
    exact shape_join (ha h.1) (hb h.2)

end Kagome.Certificate.Packed
