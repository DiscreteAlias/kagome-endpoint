import SignProof
set_option autoImplicit false
set_option profiler true
set_option exponentiation.threshold 512
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 500000
namespace Kagome.Certificate.Fast.Linear

/-- A certificate for one radix-2^384 digit of a partial sum. -/
def At (i n p d : Nat) : Prop :=
  d ≤ n * 2^320 ∧
    ∃ lo hi : Nat, p = lo + 2^(384*i) * (d + 2^384 * hi) ∧
      lo * 2^64 ≤ n * 2^(384*i)

namespace At
variable {i n m p q d e : Nat}

theorem nil (i : Nat) : At i 0 0 0 := by
  exact ⟨Nat.zero_le _, 0, 0, by simp, by simp⟩

theorem one (i v j : Nat) (hv : v < 2^320) :
    At i 1 (v <<< (384*j)) (if j = i then v else 0) := by
  unfold At
  rw [Nat.shiftLeft_eq]
  by_cases eq : j = i
  · subst j
    simp only [if_true,Nat.one_mul]
    exact ⟨Nat.le_of_lt hv, 0, 0, by simp [Nat.mul_comm], by simp⟩
  simp only [if_neg eq, Nat.one_mul]
  refine ⟨Nat.zero_le _, ?_⟩
  by_cases h : j < i
  · refine ⟨v * 2^(384*j), 0, by simp, ?_⟩
    calc
      _ = v * 2^64 * 2^(384*j) := by ac_rfl
      _ ≤ 2^320 * 2^64 * 2^(384*j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hv))
      _ = 2^(320+64+384*j) := by rw [Nat.pow_add, Nat.pow_add]
      _ ≤ 2^(384*i) := Nat.pow_le_pow_right (by decide) (by omega)
  · refine ⟨0, v * 2^(384*(j-i-1)), ?_, by simp⟩
    rw [Nat.zero_add,Nat.zero_add]
    have pow : 2^(384*j) = 2^(384*i) * 2^384 * 2^(384*(j-i-1)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    rw [pow]
    ac_rfl

theorem add (x : At i n p d) (y : At i m q e) : At i (n+m) (p+q) (d+e) := by
  obtain ⟨a,u,v,hp,b⟩ := x
  obtain ⟨c,w,z,hq,f⟩ := y
  refine ⟨by rw [Nat.add_mul]; exact Nat.add_le_add a c, u+w, v+z, ?_, ?_⟩
  · rw [hp,hq]
    simp only [Nat.mul_add]
    ac_rfl
  · rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add b f

theorem weaken (x : At i n p d) (le : n ≤ m) : At i m p d := by
  obtain ⟨a,l,r,hp,b⟩ := x
  exact ⟨Nat.le_trans a (Nat.mul_le_mul_right _ le),l,r,hp,
    Nat.le_trans b (Nat.mul_le_mul_right _ le)⟩

theorem get (h : At i n p d) (hn : n < 2^64) :
    (p >>> (384*i)) &&& (2^384-1) = d := by
  obtain ⟨digit,lo,hi,hp,small⟩ := h
  have bound : d < 2^384 := by
    apply Nat.lt_of_le_of_lt digit
    rw [show (384 : Nat) = 64+320 from rfl, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by decide))
  have base : 0 < 2^(384*i) := Nat.pow_pos (by decide)
  have low : lo < 2^(384*i) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^64)
    rw [Nat.mul_comm (2^(384*i))]
    exact Nat.lt_of_le_of_lt small (Nat.mul_lt_mul_of_pos_right hn base)
  rw [Nat.and_two_pow_sub_one_eq_mod,hp,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ base,
      Nat.div_eq_of_lt low,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]
end At

def slot (c j : Nat) := Nat.add (Nat.mul 64 c) j

/-- Transpose a matrix column into the digits for channel c. -/
def trans (c k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (trans c k n)
      (Nat.shiftLeft (shifted (mat c n k) 128) (Nat.mul 384 (slot c n)))

def front (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (front k n) (trans n k 64)

def packed (s k : Nat) :=
  bif Nat.beq s 0 then front k 7 else trans (s+6) k 64

def Valid (table : Nat → Nat) : Prop :=
  ∀ s k : Nat, s < 7 → k < 64 → table (8*k+s) = packed s k

def wt (c j y : Nat) := ew y * shifted (mat c j (ring y)) 128

theorem small_wt (c j y : Nat) : wt c j y < 2^320 := by
  unfold wt
  rw [ew_eq,shifted_eq]
  have i := coef_abs y
  have z := mat_le c j (ring y)
  have a : pn (coef y) ≤ 2^148 := by unfold pn; split <;> omega
  have b : pn ((mat c j (ring y) : Int) - 128) ≤ 2^135 := by unfold pn; split <;> omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul a b) (by decide +kernel)

theorem trans_at (c j y b n : Nat) (hj : j < 64) (hn : n ≤ 64) :
    At (slot c j) n (trans b (ring y) n * ew y)
      (if b = c ∧ j < n then wt c j y else 0) := by
  induction n with
  | zero => simp [trans]; exact At.nil _
  | succ n ih =>
    have lo := ih (by omega)
    have hi := At.one (slot c j) _ (slot b n) (small_wt b n y)
    have e : (shifted (mat b n (ring y)) 128 <<< (384 * slot b n)) * ew y =
        wt b n y <<< (384 * slot b n) := by
      simp only [wt,Nat.shiftLeft_eq]
      rw [Nat.mul_comm _ (ew y),← Nat.mul_assoc]
    change At _ (n+1) ((trans b (ring y) n +
        (shifted (mat b n (ring y)) 128 <<< (384 * slot b n))) * ew y) _
    rw [Nat.add_mul,e]
    have a := lo.add hi
    have t : slot b n = slot c j ↔ b = c ∧ n = j := by
      simp only [slot,Nat.add_eq,Nat.mul_eq]
      omega
    simp only [t] at a
    by_cases e : b = c
    · subst b
      by_cases en : n = j
      · subst n; simpa using a
      · have eq : j < n + 1 ↔ j < n := by omega
        simpa [en,eq] using a
    · simpa [e] using a

theorem front_at (c j y n : Nat) (hj : j < 64) :
    At (slot c j) (64*n) (front (ring y) n * ew y)
      (if c < n then wt c j y else 0) := by
  induction n with
  | zero => simp [front]; exact At.nil _
  | succ n ih =>
    have hi := trans_at c j y n 64 hj (Nat.le_refl _)
    have a := ih.add hi
    change At _ (64*(n+1)) ((front (ring y) n + trans n (ring y) 64) * ew y) _
    rw [Nat.add_mul, Nat.mul_succ]
    by_cases en : n = c
    · subst n; simpa [hj] using a
    · have eq : c < n+1 ↔ c < n := by omega
      simpa [en,eq] using a

def chosen (c y : Nat) : Prop := if side y = 0 then c < 7 else side y + 6 = c
instance (c y : Nat) : Decidable (chosen c y) := by
  unfold chosen
  split <;> infer_instance

def picked (c j y : Nat) := if chosen c y then wt c j y else 0

theorem key_eq (x : Nat) : Nat.land x 511 = 8 * ring x + side x := by
  rw [side_eq,ring_eq,show Nat.land x 511 = x % 512 from Nat.and_two_pow_sub_one_eq_mod x 9]
  omega

theorem one_at {tab : Nat → Nat} (ok : Valid tab) (c j y : Nat)
    (hj : j < 64) (hy : side y < 7) :
    At (slot c j) 448 (tab (Nat.land y 511) * ew y) (picked c j y) := by
  rw [key_eq,ok _ _ hy (ring_lt y)]
  unfold packed
  rw [Bool.cond_eq_ite]
  by_cases h : side y = 0
  · have hd : picked c j y = if c < 7 then wt c j y else 0 := by
      by_cases he : c < 7
      · rw [picked,if_pos (show chosen c y from by rw [chosen,if_pos h]; exact he),if_pos he]
      · rw [picked,if_neg (show ¬ chosen c y from by rw [chosen,if_pos h]; exact he),if_neg he]
    rw [if_pos (show Nat.beq (side y) 0 = true from by rw [h]; rfl),hd]
    exact front_at c j y 7 hj
  · have hd : picked c j y = if side y+6 = c ∧ j < 64 then wt c j y else 0 := by
      by_cases he : side y+6 = c
      · rw [picked,if_pos (show chosen c y from by rw [chosen,if_neg h]; exact he),if_pos ⟨he,hj⟩]
      · rw [picked,if_neg (show ¬ chosen c y from by rw [chosen,if_neg h]; exact he),if_neg (show ¬ (side y + 6 = c ∧ j < 64) from fun e => he e.1)]
    rw [if_neg (show Nat.beq (side y) 0 ≠ true from fun e => h (Nat.eq_of_beq_eq_true e)),hd]
    exact (trans_at c j y (side y+6) 64 hj (Nat.le_refl _)).weaken (by decide)

#print axioms one_at
end Kagome.Certificate.Fast.Linear
