import Linear
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Kagome.Certificate.Fast.Linear

theorem chanTab_eq (x y : Nat) : chanTab (side x) (side y) = chan x y := by
  rw [chan_eq]
  have h : ∀ s t : Fin 8,
      chanTab s t = if t.val = 0 then s.val else if t.val = s.val then s.val+6 else 13 := by
    decide +kernel
  exact h ⟨_,side_lt x⟩ ⟨_,side_lt y⟩

def pn (z : Int) : Nat := if z < 0 then z.natAbs * 2^128 else z.natAbs

theorem shifted_eq (z b : Nat) : shifted z b = pn ((z : Int) - b) := by
  change (z-b) + ((b-z) <<< 128) = _
  rw [Nat.shiftLeft_eq]
  unfold pn
  split <;> omega

theorem ew_eq (x : Nat) : ew x = pn (coef x) :=
  shifted_eq _ _

theorem pn_cast (n : Nat) : pn (n : Int) = n := by
  simp [pn,show ¬ (n : Int) < 0 by omega]

theorem pn_zero : pn 0 = 0 := pn_cast 0

def N := 2^256 - 1
def D := 2^128 - 1

theorem reduceN (v : Nat) : v * (2^128 * 2^128) % N = v % N := by
  rw [← Nat.mul_mod_mod v, show (2^128*2^128) % N = 1 by decide +kernel, Nat.mul_one]

theorem pn_mul (x y : Int) : pn x * pn y % N = pn (x*y) % N := by
  by_cases hx : x = 0
  · simp [hx,pn_zero]
  by_cases hy : y = 0
  · simp [hy,pn_zero]
  unfold pn
  rw [Int.natAbs_mul]
  by_cases a : x < 0
  · rw [if_pos a]
    by_cases b : y < 0
    · have c := Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt a) (Int.le_of_lt b)
      rw [if_pos b,if_neg (Int.not_lt_of_ge c), ← reduceN (x.natAbs * y.natAbs)]
      ac_rfl
    · rw [if_neg b,if_pos (Int.mul_neg_of_neg_of_pos a (by omega))]
      ac_rfl
  · rw [if_neg a]
    by_cases b : y < 0
    · rw [if_pos b,if_pos (Int.mul_neg_of_pos_of_neg (by omega) b), Nat.mul_assoc]
    · have c : 0 ≤ x*y := Int.mul_nonneg (by omega) (by omega)
      rw [if_neg b,if_neg (Int.not_lt_of_ge c)]

theorem pn_small (x : Int) (h : x.natAbs < 2^80) : pn x < N := by
  unfold pn N
  split <;> omega

theorem pn_product (x y z w : Int) (h : (x*y*z*w).natAbs < 2^80) :
    (pn x * pn y * pn z * pn w) % N = pn (x*y*z*w) := by
  rw [← Nat.mod_mul_mod, ← Nat.mod_mul_mod (pn x * pn y), pn_mul, Nat.mod_mul_mod (pn (x*y)), pn_mul,
      Nat.mod_mul_mod, pn_mul, Nat.mod_eq_of_lt (pn_small _ h)]

theorem pn_abs (x : Int) : pn x % D = x.natAbs % D := by
  unfold pn
  split
  · rw [← Nat.mul_mod_mod, show 2^128 % D = 1 by decide +kernel,Nat.mul_one]
  · rfl

theorem pn_product_abs (x y z w : Int) (h : (x*y*z*w).natAbs < 2^80) :
    (pn x * pn y * pn z * pn w) % D = (x*y*z*w).natAbs := by
  rw [Nat.mul_mod, pn_abs, Nat.mul_mod (pn x * pn y), pn_abs, Nat.mul_mod (pn x), pn_abs, pn_abs,
    ← Nat.mul_mod x.natAbs y.natAbs, ← Nat.mul_mod (x.natAbs*y.natAbs), ← Nat.mul_mod]
  simp only [Int.natAbs_mul] at h ⊢
  exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide +kernel))

theorem matchTerm_eq (x y : Nat) (hc : chan x y < 13) :
    matchTerm x y (chan x y) (mat (chan x y) (ring x) (ring y)) =
      (value x y).natAbs <<< (128 * laneOf x y) := by
  have h := value_bound x y
  simp only [value,if_pos hc] at h
  let m := mat (chan x y) (ring x) (ring y)
  have ha : (scale x : Int) * coef x * coef y * ((m : Int) - 128) = value x y :=
    (if_pos hc).symm
  unfold matchTerm fW
  simp only [ew_eq,shifted_eq]
  rw [← pn_cast (scale x)]
  by_cases hi : idx (delta x y) = 13
  · rw [if_pos (show Nat.beq (idx (delta x y)) 13 = true from by rw [hi];rfl)]
    rw [laneOf, if_pos hi, Nat.mul_zero, Nat.shiftLeft_zero, ← ha]
    exact pn_product_abs _ _ _ _ h
  · have hn : Nat.beq (idx (delta x y)) 13 ≠ true := fun h => hi (Nat.eq_of_beq_eq_true h)
    rw [if_neg hn, laneOf,if_neg hi]
    change (((pn (scale x : Int) * pn (coef x) * pn (coef y) * pn ((m : Int) - 128)) % N) <<<
      (128 * lane (chan x y) (idx (delta x y)))) = _
    rw [pn_product _ _ _ _ h, ha]
    unfold pn
    split
    · rw [Nat.mul_add,Nat.mul_one,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.pow_add]
      ac_rfl
    · rw [Nat.add_zero]

theorem fatom_eq (x y : Nat) : fatom x y = atom x y := by
  rw [atom_eq]
  unfold fatom
  simp only [chanTab_eq]
  by_cases hc : chan x y = 13
  · rw [if_pos (show Nat.beq (chan x y) 13 = true from by rw [hc];rfl)]
    have hz : value x y = 0 := if_neg (by omega)
    rw [hz]
    exact (Nat.zero_shiftLeft _).symm
  · have hn : Nat.beq (chan x y) 13 ≠ true := fun h => hc (Nat.eq_of_beq_eq_true h)
    have lt : chan x y < 13 := by
      rw [chan_eq] at hc ⊢
      have := side_lt x
      by_cases hy : side y = 0
      · rw [if_pos hy]; omega
      · rw [if_neg hy] at hc ⊢
        by_cases he : side y = side x
        · rw [if_pos he] at hc ⊢; omega
        · rw [if_neg he] at hc; contradiction
    rw [if_neg hn]
    by_cases hm : Nat.beq (mat (chan x y) (ring x) (ring y)) 128 = true
    · have hz : value x y = 0 := by simp [value, lt, Nat.eq_of_beq_eq_true hm]
      rw [if_pos hm,hz]; exact (Nat.zero_shiftLeft _).symm
    · rw [if_neg hm]
      exact matchTerm_eq x y lt

theorem fastSegment (a b u v : Nat) (inside : List Nat) (lo hi p count lengths : Nat)
    (h : let gs := cutGroups (unpack 8 count lengths) (clip a b u v inside)
         (groupsOK lo hi gs && Nat.beq (groupEval fatom gs) p) = true) :
    Segment a b u v inside lo hi p := by
  have eq : fatom = atom := funext (fun x => funext (fatom_eq x))
  rw [eq] at h
  exact segment _ _ _ _ _ _ _ _ count lengths h

#print axioms fastSegment
end Kagome.Certificate.Fast.Linear
