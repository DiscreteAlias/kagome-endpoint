import Std

/-!
128-bit packing for nonnegative atoms. Positive and negative contributions
can use distinct digit indices. 80 bits are reserved for an atom, and the
remaining 48 bits absorb additions. No restriction on the number of terms
is required until a digit is actually read.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Fast

/-- At each cut, the contributions strictly below the cut have total at
most n / 2^48 units of the selected digit. This bound composes even when
n is too large to extract a digit. -/
def GoodSum (n p : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, f i ≤ n * 2^80 ∧
    ∃ lo hi : Nat, p = lo + 2^(128*i) * (f i + 2^128 * hi) ∧
      lo * 2^48 ≤ n * 2^(128*i)

namespace GoodSum
variable {n m p q : Nat} {f g : Nat → Nat}

theorem nil : GoodSum 0 0 (fun _ => 0) := by
  intro i
  exact ⟨Nat.zero_le _, 0, 0, by simp, by simp⟩

theorem one (v i : Nat) (hv : v < 2^80) :
    GoodSum 1 (Nat.shiftLeft v (128*i)) (fun j => if i = j then v else 0) := by
  change GoodSum 1 (v <<< (128*i)) _
  rw [Nat.shiftLeft_eq]
  intro j
  by_cases e : i = j
  · subst j
    simp only [Nat.one_mul]
    exact ⟨Nat.le_of_lt hv, 0, 0, by simp [Nat.mul_comm], by simp⟩
  simp only [if_neg e, Nat.one_mul]
  refine ⟨Nat.zero_le _, ?_⟩
  by_cases h : i < j
  · refine ⟨v * 2^(128*i), 0, by simp, ?_⟩
    calc
      _ = v * 2^48 * 2^(128*i) := by ac_rfl
      _ ≤ 2^80 * 2^48 * 2^(128*i) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hv))
      _ = 2^(80+48+128*i) := by rw [Nat.pow_add, Nat.pow_add]
      _ ≤ 2^(128*j) := Nat.pow_le_pow_right (by decide) (by omega)
  · refine ⟨0, v * 2^(128*(i-j-1)), ?_, by simp⟩
    rw [Nat.zero_add,Nat.zero_add]
    have pow : 2^(128*i) = 2^(128*j) * 2^128 * 2^(128*(i-j-1)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    rw [pow]
    ac_rfl

theorem add (x : GoodSum n p f) (y : GoodSum m q g) :
    GoodSum (n+m) (p+q) (fun i => f i + g i) := by
  intro i
  obtain ⟨a,u,v,hp,b⟩ := x i
  obtain ⟨c,w,z,hq,d⟩ := y i
  refine ⟨by rw [Nat.add_mul]; exact Nat.add_le_add a c, u+w, v+z, ?_, ?_⟩
  · rw [hp,hq]
    simp only [Nat.mul_add]
    ac_rfl
  · rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add b d

theorem get (h : GoodSum n p f) (hn : n < 2^48) (i : Nat) :
    (p >>> (128*i)) % 2^128 = f i := by
  obtain ⟨digit,lo,hi,hp,small⟩ := h i
  have bound : f i < 2^128 := by
    apply Nat.lt_of_le_of_lt digit
    rw [show (128 : Nat) = 48+80 from rfl, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by decide))
  have base : 0 < 2^(128*i) := Nat.pow_pos (by decide)
  have low : lo < 2^(128*i) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^48)
    rw [Nat.mul_comm (2^(128*i))]
    exact Nat.lt_of_le_of_lt small (Nat.mul_lt_mul_of_pos_right hn base)
  rw [hp,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ base,
      Nat.div_eq_of_lt low,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]

end GoodSum
end Kagome.Certificate.Fast
