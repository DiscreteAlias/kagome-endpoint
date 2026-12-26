import PlainDigits
import FastMatrixData

/-!
Packed record fields and one ordered term. The selected lane contains the
magnitude. Positive and negative terms use separate lanes. Lane zero
collects every magnitude at an unlisted displacement.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Fast

def side (x : Nat) := Nat.land x 7
def ring (x : Nat) := Nat.land (Nat.shiftRight x 3) 63
def anchor (x : Nat) := Nat.land (Nat.shiftRight x 9) 255
def coef (x : Nat) : Int := Int.sub (Int.ofNat (Nat.land (Nat.shiftRight x 17) 2097151)) 1048576
def scale (x : Nat) := Nat.land (Nat.shiftRight x 38) 67108863

private theorem field_eq (x a b : Nat) :
    Nat.land (Nat.shiftRight x a) (2^b-1) = x / 2^a % 2^b := by
  change (x >>> a) &&& (2^b-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem side_eq (x : Nat) : side x = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3
theorem ring_eq (x : Nat) : ring x = x / 8 % 64 := field_eq x 3 6
theorem anchor_eq (x : Nat) : anchor x = x / 512 % 256 := field_eq x 9 8
theorem coef_eq (x : Nat) :
    coef x = ((x / 131072 % 2097152 : Nat) : Int) - 1048576 :=
  congrArg (fun n : Nat => (n : Int) - 1048576) (field_eq x 17 21)
theorem scale_eq (x : Nat) :
    scale x = x / 274877906944 % 67108864 := field_eq x 38 26

theorem side_lt (x : Nat) : side x < 8 := by rw [side_eq]; exact Nat.mod_lt _ (by decide)
theorem ring_lt (x : Nat) : ring x < 64 := by rw [ring_eq]; exact Nat.mod_lt _ (by decide)
theorem anchor_lt (x : Nat) : anchor x < 256 := by rw [anchor_eq]; exact Nat.mod_lt _ (by decide)
theorem scale_lt (x : Nat) : scale x < 67108864 := by rw [scale_eq]; exact Nat.mod_lt _ (by decide)
theorem coef_abs (x : Nat) : (coef x).natAbs ≤ 1048576 := by rw [coef_eq]; omega

def chan (x y : Nat) :=
  if side y == 0 then side x else if side y == side x then Nat.add (side x) 6 else 13

theorem chan_eq (x y : Nat) :
    chan x y = if side y = 0 then side x else if side y = side x then side x + 6 else 13 := by
  simp only [chan, beq_iff_eq]

def delta (x y : Nat) := Nat.sub (Nat.add (anchor x) 256) (anchor y)
theorem delta_eq (x y : Nat) : delta x y = anchor x + 256 - anchor y := rfl
theorem delta_lt (x y : Nat) : delta x y < 512 := by rw [delta_eq]; have := anchor_lt x; omega

/-- Four bits for each reverse index, with omitted keys implicitly zero.
Subtracting from 13 makes the default value 13. -/
def idx (d : Nat) : Nat :=
  Nat.sub 13 (Nat.land (Nat.shiftRight 0x1234000000000000000000000000005678900000000000000000000000000abcd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Nat.mul 4 d)) 15)

/-- Packed 9-bit displacements in increasing order. -/
def unidx (i : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x1208fc7a3b0280c01fefe71b89c2e0 (Nat.mul 9 i)) 511

set_option maxHeartbeats 3000000 in
theorem delta_ok : ∀ d : Fin 512, idx d ≤ 13 ∧ (idx d < 13 → unidx (idx d) = d.val) := by
  decide +kernel

theorem idx_ok : ∀ i : Fin 13, idx (unidx i) = i.val := by decide +kernel

def lane (c i : Nat) := Nat.add 1 (Nat.mul 2 (Nat.add (Nat.mul 13 c) i))
theorem lane_eq (c i : Nat) : lane c i = 1 + 2 * (13*c + i) := rfl

def value (x y : Nat) : Int :=
  if chan x y < 13 then
    (scale x : Int) * coef x * coef y * ((mat (chan x y) (ring x) (ring y) : Int) - 128)
  else 0

theorem value_bound (x y : Nat) : (value x y).natAbs < 2^80 := by
  unfold value
  split
  · simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have h : ((mat (chan x y) (ring x) (ring y) : Int) - 128).natAbs ≤ 128 := by
      have := mat_le (chan x y) (ring x) (ring y)
      omega
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt (scale_lt x))
        (coef_abs x)) (coef_abs y)) h) (by decide +kernel)
  · decide +kernel

def laneOf (x y : Nat) : Nat :=
  if idx (delta x y) = 13 then 0
  else lane (chan x y) (idx (delta x y)) + (if value x y < 0 then 1 else 0)

def contrib (x y j : Nat) : Nat :=
  if laneOf x y = j then (value x y).natAbs else 0

/-- Skip the signed multiplication whenever the channel or entry is zero. -/
def atom (x y : Nat) : Nat :=
  let c := chan x y
  if Nat.blt c 13 then
    if mat c (ring x) (ring y) == 128 then 0
    else Nat.shiftLeft (value x y).natAbs (Nat.mul 128 (laneOf x y))
  else 0

theorem atom_eq (x y : Nat) :
    atom x y = Nat.shiftLeft (value x y).natAbs (128 * laneOf x y) := by
  change atom x y = (value x y).natAbs <<< (128 * laneOf x y)
  simp only [atom, Nat.blt_eq, beq_iff_eq]
  by_cases hc : chan x y < 13
  · rw [if_pos hc]
    by_cases hm : mat (chan x y) (ring x) (ring y) = 128
    · rw [if_pos hm]
      have hz : value x y = 0 := by simp [value,hc,hm]
      rw [hz]; exact (Nat.zero_shiftLeft _).symm
    · rw [if_neg hm]; rfl
  · rw [if_neg hc, show value x y = 0 from if_neg hc]
    exact (Nat.zero_shiftLeft _).symm

theorem atoms (x y : Nat) : GoodSum 1 (atom x y) (contrib x y) := by
  rw [atom_eq]
  exact GoodSum.one _ _ (value_bound x y)

end Kagome.Certificate.Fast
