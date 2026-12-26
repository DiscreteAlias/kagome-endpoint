import Std

/-! Bit-parallel switches preserve the multiset of unsigned lanes. -/
set_option autoImplicit false
namespace Kagome.Certificate.Fast

def unpack (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => (x &&& ((1 <<< w)-1)) :: unpack w n (x >>> w)

def decodeBlocks (w n : Nat) (xs : List Nat) := xs.flatMap (unpack w n)

def starts (w n : Nat) := ((1 <<< (w*n))-1) / ((1 <<< w)-1)

def maskOK (w n m : Nat) : Bool :=
  decide (0 < w) && ((m &&& starts w n) * ((1 <<< w)-1) == m)

def mix (m x y : Nat) : Nat :=
  x ^^^ ((x ^^^ y) &&& m)

def internalOK (w n d m : Nat) : Bool :=
  maskOK w n m && (m >>> (w*(n-d)) == 0) && (m &&& (m >>> (w*d)) == 0)

def internal (w d m x : Nat) : Nat :=
  let v := (x ^^^ (x >>> (w*d))) &&& m
  x ^^^ v ^^^ (v <<< (w*d))


theorem starts_step (w n : Nat) (hw : 0 < w) :
    starts w (n+1) = 1 + 2^w * starts w n := by
  have h := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
  have hn := Nat.two_pow_pos (w*n)
  have hmul : (2^w-1) * starts w n = 2^(w*n)-1 := by
    induction n with
    | zero => simp [starts]
    | succ n ih =>
      have step : 2^(w*(n+1))-1 = (2^w-1) * (1 + 2^w * starts w n) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm,
            ih (Nat.two_pow_pos _), Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2^w)]
        have := Nat.two_pow_pos (w*n)
        have := Nat.mul_le_mul_left (2^w) this
        rw [Nat.mul_one, Nat.mul_comm (2^w)] at this
        omega
      unfold starts
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, step,
          Nat.mul_div_cancel_left _ (by omega)]
  rw [starts, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]
  apply Nat.div_eq_of_eq_mul_right (by omega)
  change _ = (2^w-1) * (1 + 2^w * starts w n)
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm,
      hmul, Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2^w)]
  have z := Nat.mul_le_mul_left (2^w) hn
  rw [Nat.mul_one, Nat.mul_comm (2^w)] at z
  omega

private theorem mask_step {w n m : Nat} (h : maskOK w (n+1) m = true) :
    (m % 2^w = 0 ∨ m % 2^w = 2^w-1) ∧ maskOK w n (m >>> w) = true := by
  simp only [maskOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq,
    Nat.one_mul] at h ⊢
  obtain ⟨hw, hm⟩ := h
  have pos := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
  have lo : (m &&& starts w (n+1)) % 2^w = m % 2 := by
    rw [Nat.and_mod_two_pow, starts_step _ _ hw, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt pos, Nat.and_one_is_mod]
    have dvd : 2 ∣ 2^w := by
      cases w with
      | zero => omega
      | succ w => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    exact Nat.mod_mod_of_dvd m dvd
  have hi : (m &&& starts w (n+1)) >>> w = (m >>> w) &&& starts w n := by
    rw [Nat.shiftRight_and_distrib, starts_step _ _ hw, Nat.shiftRight_eq_div_pow (1 + _),
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt pos, Nat.zero_add]
  have hsplit := (Nat.mod_add_div (m &&& starts w (n+1)) (2^w)).symm
  rw [lo, ← Nat.shiftRight_eq_div_pow, hi] at hsplit
  rw [hsplit, Nat.add_mul, Nat.mul_assoc] at hm
  have small : m % 2 * (2^w - 1) < 2^w := by
    rcases Nat.mod_two_eq_zero_or_one m with hh|hh <;> rw [hh] <;> simp <;> omega
  have hmod := congrArg (· % 2^w) hm.symm
  dsimp only at hmod
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small] at hmod
  have hdiv := congrArg (· / 2^w) hm
  dsimp only at hdiv
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt small, Nat.zero_add] at hdiv
  refine ⟨?_, hw, hdiv.trans (Nat.shiftRight_eq_div_pow m w).symm⟩
  rcases Nat.mod_two_eq_zero_or_one m with hh|hh <;> rw [hh] at hmod <;> simp [hmod]

private theorem mix_low {w m : Nat} (h : m % 2^w = 2^w-1) (x y : Nat) :
    mix m x y % 2^w = y % 2^w := by
  unfold mix
  rw [Nat.xor_mod_two_pow, Nat.and_mod_two_pow, h,
      Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Nat.xor_mod_two_pow, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem mix_perm (w n m x y : Nat) (h : maskOK w n m = true) :
    (unpack w n (mix m x y) ++ unpack w n (mix m y x)).Perm (unpack w n x ++ unpack w n y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n generalizing x y m with
  | zero => simp [unpack]
  | succ n ih =>
    obtain ⟨low,tail⟩ := mask_step h
    specialize ih _ (x >>> w) (y >>> w) tail
    simp only [List.count_append, unpack, List.count_cons, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.and_two_pow_sub_one_eq_mod] at ih ⊢
    have step (u v : Nat) : mix m u v >>> w = mix (m >>> w) (u >>> w) (v >>> w) := by
      simp only [mix, Nat.shiftRight_xor_distrib, Nat.shiftRight_and_distrib]
    rw [step, step]
    rcases low with low|low
    · have eq (u v : Nat) : mix m u v % 2^w = u % 2^w := by
        rw [mix, Nat.xor_mod_two_pow, Nat.and_mod_two_pow, low, Nat.and_zero, Nat.xor_zero]
      rw [eq,eq]
      omega
    · rw [mix_low low, mix_low low]
      omega


theorem unpack_append (w n d x : Nat) :
    unpack w (n+d) x = unpack w n x ++ unpack w d (x >>> (w*n)) := by
  induction n generalizing x with
  | zero => simp [unpack]
  | succ n ih =>
    rw [Nat.succ_add, unpack, unpack, ih, Nat.mul_succ, Nat.add_comm (w*n) w,
        Nat.shiftRight_add, List.cons_append]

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

private theorem shift_cancel (x d : Nat) : (x <<< d) >>> d = x := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

private theorem swap_hi (m x r q v : Nat)
    (h : q &&& m = r &&& m) (hv : v = (x ^^^ r) &&& m) :
    mix m q (r ^^^ v) = q ^^^ v ∧ mix m (r ^^^ v) q = r := by
  have hv' : v &&& m = v := by rw [hv, Nat.and_assoc, Nat.and_self]
  constructor
  · rw [mix, Nat.and_xor_distrib_right, h, Nat.and_xor_distrib_right, hv',
        ← Nat.xor_assoc (r &&& m), Nat.xor_self, Nat.zero_xor]
  · rw [mix, Nat.and_xor_distrib_right, h, Nat.and_xor_distrib_right, hv',
        Nat.xor_comm (r &&& m) v, Nat.xor_assoc v, Nat.xor_self, Nat.xor_zero,
        Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem slide (w n d x y a : Nat) (h : unpack w d y = unpack w d x)
    (hi : y >>> (w*n) = x >>> (w*n)) :
    (unpack w n y).count a + (unpack w n (x >>> (w*d))).count a =
    (unpack w n x).count a + (unpack w n (y >>> (w*d))).count a := by
  have hs (z : Nat) := congrArg (List.count a)
    ((unpack_append w n d z).symm.trans
      ((congrArg (fun k => unpack w k z) (Nat.add_comm n d)).trans (unpack_append w d n z)))
  have hx := hs x
  have hy := hs y
  rw [List.count_append,List.count_append] at hx hy
  rw [h, hi] at hy
  omega

theorem internal_perm (w n d m x : Nat) (h : internalOK w n d m = true) :
    (unpack w n (internal w d m x)).Perm (unpack w n x) := by
  simp only [internalOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hm, ht⟩, hd⟩ := h
  by_cases le : d ≤ n
  case neg =>
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero, Nat.shiftRight_zero] at ht
    simp [ht, internal, Nat.shiftLeft_eq]
  let D := w*d
  let r := x >>> D
  let v := (x ^^^ r) &&& m
  let q := x ^^^ v
  let y := q ^^^ (v <<< D)
  have eq : (q >>> D) &&& m = r &&& m := by
    unfold q v
    rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right,
        Nat.shiftRight_and_distrib, Nat.and_assoc, Nat.and_comm (m >>> D) m,
        hd, Nat.and_zero, Nat.xor_zero]
  have hv : v >>> (w*(n-d)) = 0 := by
    rw [show v = (x ^^^ r) &&& m from rfl, Nat.shiftRight_and_distrib, ht, Nat.and_zero]
  have hhi : y >>> (w*n) = q >>> (w*n) := by
    rw [show y = q ^^^ (v <<< D) from rfl, Nat.shiftRight_xor_distrib,
        show w*n = D + w*(n-d) by unfold D; rw [← Nat.mul_add, Nat.add_sub_of_le le],
        Nat.shiftRight_add (v <<< D), shift_cancel, hv, Nat.xor_zero]
  have hlo : unpack w d y = unpack w d q := by
    apply unpack_mod
    rw [show y = q ^^^ (v <<< D) from rfl, Nat.xor_mod_two_pow, Nat.shiftLeft_eq,
        show D = w*d from rfl, Nat.mul_mod_left, Nat.xor_zero]
  have hy : y >>> D = q >>> D ^^^ v := by
    rw [show y = q ^^^ (v <<< D) from rfl, Nat.shiftRight_xor_distrib, shift_cancel]
  have h1 := mix_perm w n m x r hm
  rw [show mix m r x = r ^^^ v by rw [mix, Nat.xor_comm r x]] at h1
  change (unpack w n q ++ unpack w n (r ^^^ v)).Perm (unpack w n x ++ unpack w n r) at h1
  have h2 := mix_perm w n m (q >>> D) (r ^^^ v) hm
  obtain ⟨s₁,s₂⟩ := swap_hi m x r _ v eq rfl
  rw [s₁, s₂, ← hy] at h2
  apply List.perm_iff_count.mpr
  intro a
  have c1 := List.perm_iff_count.mp h1 a
  have c2 := List.perm_iff_count.mp h2 a
  simp only [List.count_append] at c1 c2
  have c3 := slide w n d q y a hlo hhi
  change (unpack w n y).count a = _
  unfold D at c2
  omega

end Kagome.Certificate.Fast
