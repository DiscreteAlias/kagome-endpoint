import VectorFinish
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option exponentiation.threshold 512
set_option Elab.async false

namespace Kagome.Certificate.Fast.Linear.Mixed

def project (m x c i : Nat) : Nat :=
  let w := Nat.mul 384 (Nat.add (Nat.mul 64 c) (ring x))
  let d := Nat.land (Nat.shiftRight m w)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  Nat.shiftLeft (Nat.mod (Nat.mul (fW x) d)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
    (Nat.mul 128 (lane c i))

def both (m x i : Nat) : Nat :=
  let s := side x
  let a := project m x s i
  if Nat.beq s 0 then a else Nat.add a (project m x (Nat.add 6 s) i)

def pay (i x c y : Nat) := amount x c y <<< (128 * lane c i)

variable {tab : Nat → Nat}

theorem project_eq (i : Nat) (ok : Valid tab) (x c : Nat) (ys : List Nat)
    (hs : ∀ y ∈ ys, side y < 7) (hn : ys.length ≤ 255) :
    project (vecSum tab ys) x c i = (ys.map (pay i x c)).sum := by
  have ht := (vec_at ok c _ (ring_lt x) ys hs).get (by omega)
  have h := amount_sum x c ys
  change (fW x * ((vecSum tab ys >>> (384*slot c (ring x))) &&& (2^384-1)) % N) <<<
    (128 * lane c i) = _
  rw [ht,amount_add,Nat.mod_eq_of_lt (by unfold N; omega)]
  clear h ht hn hs
  induction ys with
  | nil => exact Nat.zero_shiftLeft _
  | cons y ys ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,← ih]
    simp only [pay,Nat.shiftLeft_eq,Nat.add_mul]

theorem zero (i : Nat) (x c y : Nat) (h : ¬ chosen c y) : pay i x c y = 0 := by
  unfold pay amount picked
  rw [if_neg h,Nat.mul_zero,Nat.zero_mod,Nat.zero_shiftLeft]

theorem same (i : Nat) (hn : i ≠ 13) (x y c : Nat) (e : c = chan x y) (h : chosen c y)
    (hc : c < 13) (ha : idx (delta x y) = i) :
    pay i x c y = atom x y := by
  subst c
  have ht : Nat.beq (idx (delta x y)) 13 ≠ true :=
    fun h => hn (ha.symm.trans (Nat.eq_of_beq_eq_true h))
  rw [atom_eq]
  refine Eq.trans ?_ (matchTerm_eq x y hc)
  unfold matchTerm pay amount picked wt
  simp only [if_pos h, if_neg ht]
  rw [ha,← Nat.mul_assoc]
  rfl

theorem line (i : Nat) (hn : i ≠ 13) (x y : Nat) (hx : side x < 7) (ha : idx (delta x y) = i) :
    (if side x = 0 then pay i x (side x) y
     else pay i x (side x) y + pay i x (6+side x) y) = atom x y := by
  by_cases hy : side y = 0
  · have e : side x = chan x y := by rw [chan_eq,if_pos hy]
    have h : chosen (side x) y := by simpa [chosen,hy] using hx
    rw [same i hn x y _ e h (by omega) ha]
    by_cases h0 : side x = 0
    · rw [if_pos h0]
    · rw [if_neg h0,zero i _ _ _ (by simp [chosen,hy]; omega), Nat.add_zero]
  · have h : ¬ chosen (side x) y := by simp [chosen,hy]; omega
    rw [zero i _ _ _ h]
    by_cases he : side y = side x
    · have e : 6 + side x = chan x y := by
        rw [chan_eq,if_neg hy,if_pos he,Nat.add_comm]
      have hh : chosen (6 + side x) y := by simp [chosen,hy]; omega
      rw [if_neg (by omega), Nat.zero_add, same i hn _ _ _ e hh (by omega) ha]
    · have ec : chan x y = 13 := by rw [chan_eq,if_neg hy,if_neg he]
      have a : value x y = 0 := if_neg (by omega)
      rw [atom_eq,a, zero i _ _ _ (by simp [chosen,hy]; omega)]
      simp
      exact (Nat.zero_shiftLeft _).symm

theorem both_eq (i : Nat) (hi : i ≠ 13) (ok : Valid tab) (x : Nat) (ys : List Nat)
    (hx : side x < 7) (hs : ∀ y ∈ ys, side y < 7)
    (hn : ys.length ≤ 255) (ha : ∀ y ∈ ys, idx (delta x y) = i) :
    both (vecSum tab ys) x i = rowEval atom x ys := by
  have hr := row_assemble (side x = 0) (pay i x (side x)) (pay i x (6+side x)) x ys
    (fun y hy => line i hi x y hx (ha y hy))
  unfold both
  simp only [Nat.beq_eq,Nat.add_eq]
  rw [project_eq i ok x (side x) ys hs hn,project_eq i ok x (6+side x) ys hs hn]
  exact hr

def row (ys : List Nat) (m a x : Nat) : Nat :=
  let i := idx (delta x a)
  if Nat.beq i 13 then rowEval fatom x ys else both m x i

def collapseAt (ys : List Nat) (m a : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => Nat.add (row ys m a x) (collapseAt ys m a xs)

theorem row_eq (ok : Valid tab) (a x : Nat) (ys : List Nat)
    (hx : side x < 7) (hs : ∀ y ∈ ys, side y < 7)
    (hn : ys.length ≤ 255) (ha : ∀ y ∈ ys, anchor y = anchor a) :
    row ys (vecSum tab ys) a x = rowEval atom x ys := by
  unfold row
  simp only [Nat.beq_eq]
  split
  · rw [show fatom = atom from funext (fun x => funext (fatom_eq x))]
  · rename_i ne
    exact both_eq _ ne ok x ys hx hs hn fun y hy => by rw [delta_eq,delta_eq,ha y hy]

theorem collapseAt_eq (ok : Valid tab) (a : Nat) (xs ys : List Nat)
    (hx : ∀ x ∈ xs, side x < 7) (hs : ∀ y ∈ ys, side y < 7)
    (hn : ys.length ≤ 255) (ha : ∀ y ∈ ys, anchor y = anchor a) :
    collapseAt ys (vecSum tab ys) a xs = blockEval atom ys xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    rw [collapseAt,blockEval,row_eq ok _ _ _ hx.1 hs hn ha,ih hx.2]

#print axioms collapseAt_eq
end Kagome.Certificate.Fast.Linear.Mixed
