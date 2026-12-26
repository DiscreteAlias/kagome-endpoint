import Grid

/-!
# Packed permutation layers

A balanced merge puts a row of blocks into one natural number without
changing its decoded lanes. Each bit position in the per-lane flags selects
one set of switches. The checker verifies disjointness and range at each
distance, then compares the entire result to the specified destination.
No property of the flags or of the route generator is assumed.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Fast.Flat

def joinBlock (w n x y : Nat) : Nat :=
  (x &&& ((1 <<< (w*n))-1)) + (y <<< (w*n))

-- Masking off unused high bits preserves decoding even for oversized blocks.
private theorem unpack_mod (w n x y : Nat) (h : x % 2^(w*n) = y % 2^(w*n)) :
    unpack w n x = unpack w n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (w*n) w, Nat.pow_add] at h
    have hlo := congrArg (· % (2^w)) h
    have hhi := congrArg (· / (2^w)) h
    dsimp only at hlo hhi
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),
        Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)] at hlo
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self,
        ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow] at hhi
    rw [unpack, unpack, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
        Nat.and_two_pow_sub_one_eq_mod, hlo, ih _ _ hhi]

theorem joinBlock_spec (w n x y : Nat) :
    unpack w (n+n) (joinBlock w n x y) = unpack w n x ++ unpack w n y := by
  rw [unpack_append, joinBlock, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftLeft_eq, Nat.mul_comm y, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (Nat.mod_lt x (Nat.two_pow_pos _)), Nat.zero_add]
  congr 1
  apply unpack_mod
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

def pair (w n : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | [_] => none
  | x :: y :: xs =>
    match pair w n xs with
    | some ys => some (joinBlock w n x y :: ys)
    | none => none

theorem pair_spec (w n : Nat) {xs ys : List Nat} (h : pair w n xs = some ys) :
    decodeBlocks w n xs = decodeBlocks w (n+n) ys := by
  match xs with
  | [] => simp [pair] at h; rw [h]; rfl
  | [_] => simp [pair] at h
  | x :: y :: tail =>
    simp only [pair] at h
    split at h
    next zs hz =>
      have ih := pair_spec w n hz
      have eq := Option.some.inj h
      rw [← eq]
      simp only [decodeBlocks, List.flatMap_cons, joinBlock_spec, List.append_assoc] at ih ⊢
      rw [ih]
    next => contradiction
termination_by xs

def repack (w : Nat) : Nat → Nat → List Nat → Option Nat
  | 0, _, [x] => some x
  | 0, _, _ => none
  | k+1, n, xs =>
    match pair w n xs with
    | some ys => repack w k (n+n) ys
    | none => none

theorem repack_spec (w k n : Nat) {xs : List Nat} {y : Nat} (h : repack w k n xs = some y) :
    decodeBlocks w n xs = unpack w (n <<< k) y := by
  induction k generalizing n xs with
  | zero =>
    match xs with
    | [] => simp [repack] at h
    | _::_::_ => simp [repack] at h
    | [x] =>
      simp only [repack, Option.some.injEq] at h
      simp [decodeBlocks, h]
  | succ k ih =>
    simp only [repack] at h
    split at h
    next zs hz =>
      rw [pair_spec w n hz, ih _ h]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_comm (2^k),
          ← Nat.mul_assoc, Nat.mul_two]
    next => contradiction

-- A bit in the low position of each lane expands to a full-lane mask.
private theorem mark_low (w n x : Nat) (hw : 0 < w) :
    (x &&& starts w (n+1)) % 2^w = x % 2 := by
  have pos := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
  rw [Nat.and_mod_two_pow, starts_step _ _ hw, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt pos, Nat.and_one_is_mod]
  have dvd : 2 ∣ 2^w := by
    cases w with
    | zero => omega
    | succ w => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  exact Nat.mod_mod_of_dvd x dvd

private theorem mark_high (w n x : Nat) (hw : 0 < w) :
    (x &&& starts w (n+1)) >>> w = (x >>> w) &&& starts w n := by
  have pos := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
  rw [Nat.shiftRight_and_distrib, starts_step _ _ hw, Nat.shiftRight_eq_div_pow (1 + _),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt pos, Nat.zero_add]

private theorem mark_mul (w n x : Nat) (hw : 0 < w) :
    (x &&& starts w n) * (2^w-1) &&& starts w n = (x &&& starts w n) := by
  induction n generalizing x with
  | zero => simp [starts]
  | succ n ih =>
    have hsplit := (Nat.mod_add_div (x &&& starts w (n+1)) (2^w)).symm
    rw [mark_low _ _ _ hw, ← Nat.shiftRight_eq_div_pow, mark_high _ _ _ hw] at hsplit
    have positive := Nat.two_pow_pos w
    have small : x % 2 * (2^w - 1) < 2^w := by
      rcases Nat.mod_two_eq_zero_or_one x with hh|hh <;> rw [hh] <;> simp <;> omega
    rw [hsplit, Nat.add_mul, Nat.mul_assoc]
    let A := x % 2 * (2 ^ w - 1) + 2 ^ w * ((x >>> w &&& starts w n) * (2 ^ w - 1))
    have hsum := Nat.mod_add_div (A &&& starts w (n+1)) (2^w)
    rw [← Nat.shiftRight_eq_div_pow, mark_low _ _ _ hw, mark_high _ _ _ hw] at hsum
    have hm2 : 2^w % 2 = 0 := by
      cases w with
      | zero => omega
      | succ w => rw [Nat.pow_succ, Nat.mul_mod_left]
    have he : (2^w-1) % 2 = 1 := by
      have := Nat.two_pow_pos w
      omega
    unfold A at hsum
    rw [Nat.shiftRight_eq_div_pow (_ + _), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt small, Nat.zero_add, ih, Nat.add_mod, Nat.mul_mod (2^w),
        hm2, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod,
        Nat.mul_mod, he, Nat.mul_one, Nat.mod_mod, Nat.mod_mod] at hsum
    exact hsum.symm

def mask (w n x : Nat) : Nat :=
  (x &&& starts w n) * ((1 <<< w)-1)

theorem mask_ok (w n x : Nat) (hw : 0 < w) : maskOK w n (mask w n x) = true := by
  simp only [mask, maskOK, Nat.shiftLeft_eq, Nat.one_mul, mark_mul _ _ _ hw, hw,
    decide_true, beq_self_eq_true, Bool.and_self]

def drive (w n : Nat) (flags : Nat) : List Nat → Nat → Nat → Option Nat
  | [], _, x => some x
  | d::ds, i, x =>
    let m := mask w n (flags >>> i)
    if (m >>> (w*(n-d)) == 0) && (m &&& (m >>> (w*d)) == 0) then
      drive w n flags ds (i+1) (internal w d m x)
    else none

theorem drive_perm (w n flags : Nat) (hw : 0 < w) {ds : List Nat} {i x y : Nat}
    (h : drive w n flags ds i x = some y) : (unpack w n y).Perm (unpack w n x) := by
  induction ds generalizing i x with
  | nil => simp [drive] at h; rw [h]
  | cons d ds ih =>
    simp only [drive] at h
    split at h
    next ok =>
      have hm := mask_ok w n (flags >>> i) hw
      have hh : internalOK w n d (mask w n (flags >>> i)) = true := by
        simp only [internalOK, hm, Bool.true_and]
        exact ok
      exact (ih h).trans (internal_perm w n d _ x hh)
    next => contradiction

def verify (w n k : Nat) (ds : List Nat) (flags : Nat) (xs ys : List Nat) : Bool :=
  match repack w k n xs, repack w k n ys with
  | some x, some y => drive w (n <<< k) flags ds 0 x == some y
  | _, _ => false

theorem certify (w n k : Nat) (ds : List Nat) (flags : Nat) (xs ys : List Nat)
    (hw : 0 < w) (h : verify w n k ds flags xs ys = true) : RowPerm w n xs ys := by
  simp only [verify] at h
  split at h
  next a b ha hb =>
    unfold RowPerm
    rw [repack_spec w k n ha, repack_spec w k n hb]
    exact (drive_perm w (n <<< k) flags hw (eq_of_beq h)).symm
  next => contradiction

end Kagome.Certificate.Fast.Flat
