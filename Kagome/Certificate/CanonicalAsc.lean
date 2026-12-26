import Switch

/-!
Check strict increase within a packed block by one subtraction. The
upper bit of every lane is reserved. Adding half the lane base minus
one before subtracting the preceding digit prevents all borrows.
The high bit survives exactly when the next digit is strictly larger.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Fast

private def high (w : Nat) := 2^(w-1)
private def heads (w n : Nat) := high w * starts w n
private def delta (w n lo x : Nat) :=
  x + (high w-1) * starts w n + 2^(w*(n+1)) - (lo + 2^w * x)

private def lane (w n lo x : Nat) :=
  Nat.beq (Nat.land x (heads w n)) 0 &&
  Nat.beq (Nat.land (delta w n lo x) (heads w n)) (heads w n)

private theorem twice (w : Nat) (hw : 0 < w) : 2^w = high w * 2 := by
  unfold high
  rw [← Nat.pow_succ, show (w-1).succ = w by omega]

private theorem split_heads (w n : Nat) (hw : 0 < w) :
    heads w (n+1) % 2^w = high w ∧ heads w (n+1) >>> w = heads w n := by
  have h : high w < 2^w := by
    rw [twice _ hw]
    have : 0 < high w := Nat.two_pow_pos _
    omega
  unfold heads
  rw [starts_step _ _ hw, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (high w),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h, Nat.zero_add]
  exact ⟨rfl,rfl⟩

private theorem under {w d : Nat} (hw : 0 < w) (hd : d < 2^w)
    (mask : d &&& high w = 0) : d < high w := by
  apply Classical.byContradiction
  intro h
  have hb := congrArg (fun x : Nat => x.testBit (w-1)) mask
  simp only [Nat.testBit_and, high, Nat.testBit_two_pow_self, Bool.and_true,
    Nat.zero_testBit] at hb
  have small : d - high w < 2^(w-1) := by
    rw [twice _ hw] at hd
    change d - high w < high w
    omega
  have eq : d = 2^(w-1) + (d - high w) := (Nat.add_sub_of_le (Nat.le_of_not_gt h)).symm
  rw [eq,Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow small] at hb
  contradiction

private theorem delta_step {w n lo x : Nat} (hw : 0 < w) (past : lo < high w)
    (hx : x < 2^(w*(n+1))) (hd : x % 2^w < high w) :
    let d := x % 2^w
    delta w (n+1) lo x % 2^w = d + (high w-1) - lo ∧
    delta w (n+1) lo x >>> w = delta w n d (x >>> w) := by
  let d := x % 2^w
  let u := x >>> w
  have decomp : d + 2^w * u = x := by
    simp only [d,u,Nat.shiftRight_eq_div_pow,Nat.mod_add_div]
  have top : x ≤ u + (high w - 1) * starts w n + 2^(w*(n+1)) := Nat.le_trans (Nat.le_of_lt hx) (Nat.le_add_left _ _)
  have small : d + (high w-1) - lo < 2^w := by
    have t := twice w hw
    change d < high w at hd
    omega
  have le : lo ≤ d + (high w-1) := by omega
  have main : delta w (n+1) lo x =
      (d + (high w-1) - lo) + 2^w * delta w n d u := by
    have a : x + (high w-1) * starts w (n+1) + 2^(w*(n+1+1)) =
        d + (high w-1) + 2^w * (u + (high w - 1) * starts w n + 2^(w*(n+1))) := by
      rw [Nat.mul_succ w (n+1), Nat.add_comm (w*(n+1)), Nat.pow_add, starts_step _ _ hw,
        Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (high w-1), Nat.mul_add (2^w) _ (2^_),
        Nat.mul_add (2^w) u]
      omega
    unfold delta
    rw [a, decomp, Nat.mul_sub]
    have big := Nat.mul_le_mul_left (2^w) top
    omega
  change _ % _ = d + _ - lo ∧ _ = delta w n d u
  rw [main, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt small, Nat.zero_add]
  exact ⟨rfl,rfl⟩

private theorem lane_step {w n lo x : Nat} (hw : 0 < w) (past : lo < high w)
    (hx : x < 2^(w*(n+1))) (test : lane w (n+1) lo x = true) :
    let d := x % 2^w
    lo < d ∧ d < high w ∧ lane w n d (x >>> w) = true := by
  simp only [lane, Bool.and_eq_true, Nat.beq_eq] at test ⊢
  obtain ⟨h₁,h₂⟩ := split_heads w n hw
  change x &&& heads w (n+1) = 0 ∧
    delta w (n+1) lo x &&& heads w (n+1) = heads w (n+1) at test
  have m := congrArg (· % 2^w) test.1
  simp only [Nat.and_mod_two_pow,h₁,Nat.zero_mod] at m
  have lim := under hw (Nat.mod_lt _ (Nat.two_pow_pos _)) m
  obtain ⟨d₁,d₂⟩ := delta_step hw past hx lim
  have top := congrArg (· % 2^w) test.2
  simp only [Nat.and_mod_two_pow,h₁,d₁] at top
  have a := Nat.and_le_left (n:=x%2^w + (high w-1)-lo) (m:=high w)
  rw [top] at a
  refine ⟨by omega,lim,?_,?_⟩
  · have b := congrArg (· >>> w) test.1
    simp only [Nat.shiftRight_and_distrib,h₂,Nat.zero_shiftRight] at b
    exact b
  · have c := congrArg (· >>> w) test.2
    simp only [Nat.shiftRight_and_distrib,h₂,d₂] at c
    exact c

private def last (w : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, _, x => (x >>> (w*n)) % 2^w

private theorem last_step (w n lo x : Nat) :
    last w (n+1) lo x = last w n (x%2^w) (x >>> w) := by
  cases n with
  | zero => simp [last]
  | succ n =>
    simp only [last, Nat.mul_succ, Nat.add_comm (w*n) w, Nat.shiftRight_add]

private def Strict (lo : Nat) (xs : List Nat) :=
  (∀ i ∈ xs, lo < i) ∧ xs.Pairwise (· < ·)

private theorem strict_cons {lo d : Nat} {xs : List Nat} (hd : lo < d) (hs : Strict d xs) :
    Strict lo (d :: xs) := by
  rw [Strict,List.forall_mem_cons,List.pairwise_cons]
  exact ⟨⟨hd, fun i hi => Nat.lt_trans hd (hs.1 i hi)⟩,hs.1,hs.2⟩

private theorem lane_sound {w n lo x : Nat} {ys : List Nat} (hw : 0 < w)
    (past : lo < high w) (hx : x < 2^(w*n)) (test : lane w n lo x = true)
    (rest : Strict (last w n lo x) ys) :
    Strict lo (((unpack w n x).filter (· != 0)) ++ ys) := by
  induction n generalizing lo x with
  | zero => exact rest
  | succ n ih =>
    obtain ⟨gt,lim,next⟩ := lane_step hw past hx test
    have hq : x >>> w < 2^(w*n) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      rw [Nat.mul_succ, Nat.pow_add] at hx
      exact hx
    rw [last_step] at rest
    rw [unpack, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
      List.filter_cons, if_pos (bne_iff_ne.mpr (by omega : x % 2^w ≠ 0)), List.cons_append]
    exact strict_cons gt (ih lim hq next rest)

private theorem unpack_zero (w n : Nat) : (unpack w n 0).filter (· != 0) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unpack,ih]

private theorem truncate {w n m x : Nat} (hm : m ≤ n) (hx : x < 2^(w*m)) :
    (unpack w n x).filter (· != 0) = (unpack w m x).filter (· != 0) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [unpack_append, List.filter_append, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx,
    unpack_zero, List.append_nil]

private def go (w n : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | x::xs, lo, count =>
    let m := min n count
    Nat.ble (Nat.add lo 1) (high w) && Nat.ble (Nat.add x 1) (2^(w*m)) &&
      lane w m lo x && go w n xs (last w m lo x) (count-m)

def ascending (w n count : Nat) (xs : List Nat) := go w n xs 0 count

private theorem go_sound {w n count lo : Nat} {xs : List Nat} (hw : 0 < w)
    (h : go w n xs lo count = true) :
    Strict lo ((decodeBlocks w n xs).filter (· != 0)) := by
  induction xs generalizing count lo with
  | nil => simp [Strict,decodeBlocks]
  | cons x xs ih =>
    simp only [go, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
    obtain ⟨⟨⟨prev,lim⟩,ok⟩,next⟩ := h
    rw [show decodeBlocks w n (x::xs) = unpack w n x ++ decodeBlocks w n xs from
      List.flatMap_cons, List.filter_append, truncate (Nat.min_le_left n count) lim]
    exact lane_sound hw prev lim ok (ih next)

theorem ascending_sound {w n count : Nat} {xs : List Nat} (hw : 0 < w)
    (h : ascending w n count xs = true) : ((decodeBlocks w n xs).filter (· != 0)).Nodup :=
  List.Pairwise.imp (fun lt => Nat.ne_of_lt lt) (go_sound hw h).2

end Kagome.Certificate.Fast
