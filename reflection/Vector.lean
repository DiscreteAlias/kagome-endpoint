import VectorCore
set_option autoImplicit false
set_option profiler true
set_option exponentiation.threshold 512
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 150000

namespace Kagome.Certificate.Fast.Linear
variable {tab : Nat → Nat}

#check "start vec_at"
theorem vec_at (ok : Valid tab) (c j : Nat) (hj : j < 64) (ys : List Nat)
    (hs : ∀ y ∈ ys, side y < 7) :
    At (slot c j) (448 * ys.length) (vecSum tab ys) (ys.map (picked c j)).sum := by
  induction ys with
  | nil => exact At.nil (slot c j)
  | cons y ys ih =>
    rw [List.forall_mem_cons] at hs
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,List.map_cons,List.sum_cons,vecSum,Nat.add_eq,Nat.mul_eq]
    exact (one_at ok c j y hj hs.1).add (ih hs.2)

#check "start amount"
def amount (x c y : Nat) := fW x * picked c (ring x) y % N

#check "pnBound"
theorem pnBound (a b c d : Int) (hv : (a*b*c*d).natAbs < 2^80) :
    (pn a * pn b * pn c * pn d) % N < 2^208 := by
  rw [pn_product _ _ _ _ hv]
  unfold pn
  split <;> omega

#check "boundAux"
theorem boundAux (x y m : Nat) (hm : m ≤ 255) :
    (fW x * (ew y * shifted m 128)) % N < 2^208 := by
  have hv : ((scale x : Int) * coef x * coef y * ((m : Int) - 128)).natAbs < 2^80 := by
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    have a : ((m : Int) - 128).natAbs ≤ 128 := by omega
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt (scale_lt x))
        (coef_abs x)) (coef_abs y)) a) (by decide +kernel)
  rw [fW,Nat.mul_eq,ew_eq,ew_eq,shifted_eq,← Nat.mul_assoc,← pn_cast (scale x)]
  exact pnBound _ _ _ _ hv

#check "start amount_lt"
theorem amount_lt (x c y : Nat) : amount x c y < 2^208 := by
  unfold amount picked
  by_cases h : chosen c y
  · rw [if_pos h]
    exact boundAux x y _ (mat_le _ _ _)
  · rw [if_neg h,Nat.mul_zero,Nat.zero_mod]
    exact Nat.two_pow_pos _

#check "start generic_add"
theorem generic_add (a n : Nat) (f g : Nat → Nat) (h : ∀ y, a * f y % n = g y)
    (ys : List Nat) :
    a * (ys.map f).sum % n = (ys.map g).sum % n := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    rw [Nat.add_mod,h,ih,Nat.add_mod_mod]

#check "start amount_add"
theorem amount_add (x c : Nat) (ys : List Nat) :
    fW x * (ys.map (picked c (ring x))).sum % N =
      (ys.map (amount x c)).sum % N :=
  generic_add (fW x) N _ _ (fun _ => rfl) ys

#check "start amount_sum"
theorem amount_sum (x c : Nat) (ys : List Nat) :
    (ys.map (amount x c)).sum ≤ ys.length * 2^208 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (Nat.le_of_lt (amount_lt _ _ _))

#check "start payment"
def payment (x c y : Nat) := amount x c y <<< (128 * lane c 6)

#check "start evalCh_eq"
theorem evalCh_eq (ok : Valid tab) (x c : Nat) (ys : List Nat)
    (hs : ∀ y ∈ ys, side y < 7) (hn : ys.length ≤ 255) :
    evalCh (vecSum tab ys) x c = (ys.map (payment x c)).sum := by
  have ht := (vec_at ok c _ (ring_lt x) ys hs).get (by omega)
  have ch : 1664 + 3328*c = 128*lane c 6 := by rw [lane_eq]; omega
  have h := amount_sum x c ys
  change (fW x * ((vecSum tab ys >>> (384*slot c (ring x))) &&& (2^384-1)) % N) <<<
    (1664 + 3328*c) = _
  rw [ht,ch,amount_add,Nat.mod_eq_of_lt (by unfold N; omega)]
  clear h ht hn hs
  induction ys with
  | nil => exact Nat.zero_shiftLeft _
  | cons y ys ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,← ih]
    simp only [payment,Nat.shiftLeft_eq,Nat.add_mul]

#check "start pick_zero"
theorem pick_zero (x c y : Nat) (h : ¬ chosen c y) : payment x c y = 0 := by
  unfold payment amount picked
  rw [if_neg h,Nat.mul_zero,Nat.zero_mod,Nat.zero_shiftLeft]

#check "start pick_atom"
theorem pick_atom (x y c : Nat) (e : c = chan x y) (h : chosen c y)
    (hc : c < 13) (ha : anchor x = anchor y) :
    payment x c y = atom x y := by
  subst c
  have hi : idx (delta x y) = 6 := by
    rw [delta_eq, ha, show anchor y + 256 - anchor y = 256 by omega]
    decide +kernel
  have hn : Nat.beq (idx (delta x y)) 13 ≠ true := by rw [hi]; decide
  rw [atom_eq]
  refine Eq.trans ?_ (matchTerm_eq x y hc)
  unfold matchTerm payment amount picked wt
  simp only [if_pos h, if_neg hn]
  rw [hi,← Nat.mul_assoc]
  rfl

#check "start row_single"
theorem row_single (x y : Nat) (hx : side x < 7) (ha : anchor x = anchor y) :
    (if side x = 0 then payment x (side x) y
     else payment x (side x) y + payment x (6+side x) y) = atom x y := by
  by_cases hy : side y = 0
  · have e : side x = chan x y := by rw [chan_eq,if_pos hy]
    have h : chosen (side x) y := by simpa [chosen,hy] using hx
    rw [pick_atom x y _ e h (by omega) ha]
    by_cases h0 : side x = 0
    · rw [if_pos h0]
    · rw [if_neg h0,pick_zero _ _ _ (by simp [chosen,hy]; omega), Nat.add_zero]
  · have h : ¬ chosen (side x) y := by simp [chosen,hy]; omega
    rw [pick_zero _ _ _ h]
    by_cases he : side y = side x
    · have e : 6 + side x = chan x y := by
        rw [chan_eq,if_neg hy,if_pos he,Nat.add_comm]
      have hh : chosen (6 + side x) y := by simp [chosen,hy]; omega
      rw [if_neg (by omega), Nat.zero_add, pick_atom _ _ _ e hh (by omega) ha]
    · have ec : chan x y = 13 := by rw [chan_eq,if_neg hy,if_neg he]
      have a : value x y = 0 := if_neg (by omega)
      rw [atom_eq,a, pick_zero _ _ _ (by simp [chosen,hy]; omega)]
      simp
      exact (Nat.zero_shiftLeft _).symm

#check "start row_assemble"
theorem row_assemble (p : Prop) [Decidable p] (f g : Nat → Nat) (x : Nat) (ys : List Nat)
    (h : ∀ y ∈ ys, (if p then f y else f y + g y) = atom x y) :
    (if p then (ys.map f).sum else (ys.map f).sum + (ys.map g).sum) = rowEval atom x ys := by
  induction ys with
  | nil => simp [rowEval]
  | cons y ys ih =>
    rw [List.forall_mem_cons] at h
    rw [rowEval,Nat.add_eq,← ih h.2,← h.1]
    simp only [List.map_cons,List.sum_cons]
    by_cases hp : p
    · simp only [if_pos hp]
    · simp only [if_neg hp]
      exact Nat.add_add_add_comm _ _ _ _

#check "start rowV_eq"
theorem rowV_eq (ok : Valid tab) (x : Nat) (ys : List Nat)
    (hx : side x < 7) (hs : ∀ y ∈ ys, side y < 7)
    (hn : ys.length ≤ 255) (ha : ∀ y ∈ ys, anchor x = anchor y) :
    rowV (vecSum tab ys) x = rowEval atom x ys := by
  have hr := row_assemble (side x = 0) (payment x (side x)) (payment x (6+side x)) x ys
    (fun y hy => row_single x y hx (ha y hy))
  unfold rowV
  simp only [Nat.beq_eq,Nat.add_eq]
  rw [evalCh_eq ok x (side x) ys hs hn,evalCh_eq ok x (6+side x) ys hs hn]
  exact hr

#check "start collapse_eq"
theorem collapse_eq (ok : Valid tab) (xs ys : List Nat)
    (hs : ∀ y ∈ ys, side y < 7) (hn : ys.length ≤ 255)
    (ha : ∀ x ∈ xs, side x < 7 ∧ ∀ y ∈ ys, anchor x = anchor y) :
    collapse (vecSum tab ys) xs = blockEval atom ys xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ha
    rw [collapse,blockEval,rowV_eq ok _ _ ha.1.1 hs hn ha.1.2,ih ha.2]

#check "start fastBlock_eq"
theorem fastBlock_eq (ok : Valid tab) (xs : List Nat) :
    fastBlock tab xs = blockEval atom xs xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [fastBlock]
    split
    · rename_i h
      simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Nat.beq_eq] at h
      exact collapse_eq ok _ _ (fun y hy => Nat.lt_succ_of_le (h.2 y hy).1) h.1
        (fun a ha => ⟨Nat.lt_succ_of_le (h.2 a ha).1,
          fun b hb => (h.2 a ha).2.symm.trans (h.2 b hb).2⟩)
    · rw [show fatom = atom from funext (fun x => funext (fatom_eq x))]

#check "start veval_eq"
theorem veval_eq (ok : Valid tab) (gs : List (List Nat)) :
    veval tab gs = groupEval atom gs := by
  induction gs with
  | nil => rfl
  | cons xs gs ih =>
    rw [veval,groupEval,fastBlock_eq ok,ih]

#check "start vectorSegment"
theorem vectorSegment (ok : Valid tab) (a b u v : Nat) (inside : List Nat)
    (lo hi p count lengths : Nat)
    (h : let gs := cutGroups (unpack 8 count lengths) (clip a b u v inside)
         (groupsOK lo hi gs && Nat.beq (veval tab gs) p) = true) :
    Segment a b u v inside lo hi p := by
  have eq : veval tab = groupEval atom := funext (veval_eq ok)
  rw [eq] at h
  exact segment _ _ _ _ _ _ _ _ count lengths h

#print axioms vectorSegment
end Kagome.Certificate.Fast.Linear
