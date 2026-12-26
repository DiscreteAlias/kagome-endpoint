import Kagome.Certificate.FastCode
import Atoms
import Groups

/-! Decoding the packed signs, displacements and checked spectator keys. -/
set_option autoImplicit false
namespace Kagome.Certificate.Fast
open Exterior
set_option maxHeartbeats 3000000

structure Fields (e : Hit) : Prop where
  sideOK : side (encode e) = e.side
  ringOK : ring (encode e) = e.focus.ring.val
  anchorOK : anchor (encode e) = anchorCode e.focus.anchor
  coefOK : coef (encode e) = e.focus.coeff
  scaleOK : (scale (encode e) : Int) = factor e.focus.outside
  keyOK : extKey (encode e) = outsideCode e.focus.outside

theorem Fits.fields {e : Hit} (h : Fits e) : Fields e := by
  obtain ⟨a,b,c,d,g,_⟩ := h
  have bm : anchorCode e.focus.anchor < 256 := by
    unfold posOK at b
    unfold anchorCode
    omega
  have r := e.focus.ring.isLt
  have t : ∀ n, extKey n = n / 18446744073709551616 := by
    intro n
    change n >>> 64 = _
    rw [Nat.shiftRight_eq_div_pow]
  constructor <;> simp only [side_eq,ring_eq,anchor_eq,coef_eq,scale_eq,t,encode] <;> omega

def box (z : Pos) : Bool :=
  decide (-6 ≤ z.x ∧ z.x ≤ 6 ∧ -9 ≤ z.y ∧ z.y ≤ 9)
def disp (z : Pos) : Nat := (z.x * 32 + z.y + 256).toNat
def inv (d : Nat) : Pos := ⟨((d+16)/32 : Nat) - (8:Int), ((d+16)%32 : Nat) - (16:Int)⟩
def slot (z : Pos) : Nat := if box z then idx (disp z) else 13

theorem inv_disp (z : Pos) (h : box z = true) : inv (disp z) = z := by
  cases z
  simp only [box,decide_eq_true_eq] at h
  simp only [disp,inv,Pos.mk.injEq]
  omega

theorem slot_inv (z : Pos) (h : slot z ≠ 13) : slot z < 13 ∧ inv (unidx (slot z)) = z := by
  by_cases b : box z = true
  · have k : disp z < 512 := by
      simp only [box,decide_eq_true_eq] at b
      unfold disp
      omega
    have eq : slot z = idx (disp z) := if_pos b
    rw [eq] at h ⊢
    obtain ⟨m,p⟩ := delta_ok ⟨disp z,k⟩
    have a := Nat.lt_of_le_of_ne m h
    exact ⟨a,(congrArg inv (p a)).trans (inv_disp z b)⟩
  · exact False.elim (h (if_neg b))

theorem hit_delta {e u : Hit} (x : Fits e) (y : Fits u) :
    idx (delta (encode e) (encode u)) = slot (e.focus.anchor.minus u.focus.anchor) := by
  have a := x.2.1
  have b := y.2.1
  unfold posOK at a b
  have ok : box (e.focus.anchor.minus u.focus.anchor) = true := by
    simp only [box,Pos.minus,decide_eq_true_eq]; omega
  rw [delta_eq,x.fields.anchorOK,y.fields.anchorOK,slot,if_pos ok]
  apply congrArg idx
  simp only [anchorCode,disp,Pos.minus]
  omega

def peek (f : Nat → Nat) (c : Nat) (z : Pos) : Int :=
  if slot z = 13 then 0 else (f (lane c (slot z)) : Int) - f (lane c (slot z) + 1)

def pull (f : Nat → Nat) (c : Nat) (op : Bond) (z : Pos) : Int :=
  match op with
  | .create _ => peek f c z + peek f c z.opposite
  | _ => peek f c z

theorem peek_pair {x y : Nat} {d : Pos} (hd : idx (delta x y) = slot d)
    (hz : contrib x y 0 = 0) (c : Nat) (z : Pos) :
    peek (contrib x y) c z = if chan x y = c then deposit z d (value x y) else 0 := by
  by_cases out : slot d = 13
  · have v : value x y = 0 := by
      simp only [contrib,laneOf,hd,out,↓reduceIte] at hz
      omega
    simp [peek,contrib,v,deposit]
  have bd := slot_inv d out
  by_cases bad : slot z = 13
  · have neq : d ≠ z := fun h => out (h.symm ▸ bad)
    simp [peek,bad,deposit,neq]
  have bz := slot_inv z bad
  by_cases m : chan x y = c ∧ d = z
  · obtain ⟨a,rfl⟩ := m
    simp only [peek,contrib,laneOf,hd,out,deposit,a,↓reduceIte]
    split <;> simp <;> omega
  have u : chan x y ≠ c ∨ slot d ≠ slot z := by
    by_cases a : chan x y = c
    · exact Or.inr fun h => m ⟨a,bd.2.symm.trans ((congrArg (fun i => inv (unidx i)) h).trans bz.2)⟩
    · exact Or.inl a
  have g : laneOf x y ≠ lane c (slot z) ∧ laneOf x y ≠ lane c (slot z) + 1 := by
    simp only [laneOf,hd,out,↓reduceIte,lane_eq]
    split <;> omega
  rw [peek,if_neg bad,contrib,if_neg g.1,contrib,if_neg g.2]
  by_cases v : chan x y = c
  · have ne : d ≠ z := fun h => m ⟨v,h⟩
    simp [v,deposit,ne]
  · simp [v]

theorem pull_pair {x y : Nat} {d : Pos} (hd : idx (delta x y) = slot d)
    (hz : contrib x y 0 = 0) (c : Nat) (op : Bond) (z : Pos) :
    pull (contrib x y) c op z =
      if chan x y = c then displaced op z d (value x y) else 0 := by
  have eq : d = z.opposite ↔ d.opposite = z := by
    cases d; cases z; simp only [Pos.opposite, Pos.mk.injEq]; omega
  cases op <;> by_cases h : chan x y = c <;>
    simp only [pull,displaced,peek_pair hd hz,h,deposit,eq,↓reduceIte,Int.zero_add]

/-- Integer matrix entries and the selected sides for one type of bond. -/
structure Channel (c a b : Nat) (op : Bond) : Prop where
  lt : c < 13
  matchSides : ∀ u v : Nat, u < 7 → v < 7 →
    ((if v = 0 then u else if v = u then u+6 else 13) = c ↔ u = a ∧ v = b)
  matrix : ∀ j k : Fin 64, (mat c j.val k.val : Int) - 128 = localValue op j k

def pairVec (x y : Nat) : Nat → Nat := if extKey x = extKey y then contrib x y else fun _ => 0

theorem read_pair {c a b : Nat} {op : Bond} (ch : Channel c a b op)
    (z : Pos) {e u : Hit} (x : Fits e) (y : Fits u)
    (guard : pairVec (encode e) (encode u) 0 = 0) :
    pull (pairVec (encode e) (encode u)) c op z = line a b op z e u := by
  have m : extKey (encode e) = extKey (encode u) ↔ u.focus.outside = e.focus.outside := by
    rw [x.fields.keyOK,y.fields.keyOK,outside_eq x.2.2.2.2.2 y.2.2.2.2.2,eq_comm]
  unfold pairVec at guard ⊢
  by_cases h : u.focus.outside = e.focus.outside
  · rw [if_pos (m.mpr h)] at guard ⊢
    rw [pull_pair (hit_delta x y) guard]
    have cm : chan (encode e) (encode u) = c ↔ e.side = a ∧ u.side = b := by
      rw [chan_eq,x.fields.sideOK,y.fields.sideOK,ch.matchSides _ _ x.1 y.1]
    by_cases g : chan (encode e) (encode u) = c
    · obtain ⟨r,s⟩ := cm.mp g
      simp only [line,r,s,h,↓reduceIte,value,g,ch.lt,x.fields.scaleOK,x.fields.coefOK,
        y.fields.coefOK,x.fields.ringOK,y.fields.ringOK,ch.matrix,pair,and_self]
    · simp only [if_neg g,line,h,and_true,if_neg (mt cm.mpr g)]
  · rw [if_neg (mt m.mp h)]
    cases op <;> simp [pull,peek,line,h]

end Kagome.Certificate.Fast
