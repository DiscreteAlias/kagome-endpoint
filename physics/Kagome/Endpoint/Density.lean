import Kagome.Endpoint.Stitch

/-!
# Repeating a one-excess packet with fixed positive density

Only the monochromatic guard centres have to lie in the specified half-open
square. The physical separation theorem already handles shared exterior sites.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Endpoint.Density

open Spin Finset Variational
open Plateau (Spins)
open Kagome.Fixed.Packing (Point linear linear_injective)

variable {b r t L n : ℕ} {Δ ε : ℝ}

def box (b : ℕ) (x : Sq L) : Finset (Sq L) :=
  univ.image fun p : Point b => x + ((p.1.val : ZMod L), (p.2.val : ZMod L))

/-- The local input asks for a single trial at any aligned origin. It places
no condition on how the independently chosen trials are related. -/
def Fits (b r : ℕ) (Δ ε : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : Sq (side n), hue (side_three n) x = 0 →
    ∃ C : Finset (Sq (side n)), ∃ U : Finset (Spins (Sq (side n))),
      C ⊆ box b x ∧ C.card = r ∧ (∀ y ∈ C, hue (side_three n) y = 0) ∧
      Covers (ex (side n)) (ey (side n)) C U ∧
      Attains (ex (side n)) (ey (side n)) Δ U (r + 1) ε

def base (L b : ℕ) (i : Point t) : Sq L :=
  (((i.1.val * b : ℕ) : ZMod L), ((i.2.val * b : ℕ) : ZMod L))

theorem base_colour (hL : 3 ∣ L) (h3 : 3 ∣ b) (i : Point t) :
    hue hL (base L b i) = 0 := by
  have hb : (b : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff b 3).mpr h3
  change ZMod.castHom hL (ZMod 3) ((i.1.val * b : ℕ) : ZMod L) -
    ZMod.castHom hL (ZMod 3) ((i.2.val * b : ℕ) : ZMod L) = 0
  rw [map_natCast, map_natCast, Nat.cast_mul, Nat.cast_mul, hb, mul_zero, mul_zero, sub_self]

theorem coordinate_unique (h : t * b ≤ L) {i j : Fin t} {p q : Fin b}
    (he : ((i.val * b : ℕ) : ZMod L) + p.val = ((j.val * b : ℕ) : ZMod L) + q.val) :
    i = j := by
  rw [← Nat.cast_add, ← Nat.cast_add] at he
  have eq := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
  have hi : i.val * b + p.val < L := (linear h (i, p)).isLt
  have hj : j.val * b + q.val < L := (linear h (j, q)).isLt
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at eq
  have e : (i, p) = (j, q) := linear_injective h (Fin.ext eq)
  exact congrArg Prod.fst e

theorem disjoint_boxes (h : t * b ≤ L) {i j : Point t} (ne : i ≠ j) :
    Disjoint (box b (base L b i)) (box b (base L b j)) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨x, _, rfl⟩ := mem_image.mp hp
  obtain ⟨y, _, he⟩ := mem_image.mp hq
  exact ne (Prod.ext (coordinate_unique h (p := x.1) (q := y.1) (congrArg Prod.fst he.symm))
    (coordinate_unique h (p := x.2) (q := y.2) (congrArg Prod.snd he.symm)))

/-- Any fitting square array of packet origins gives an exact trial, including
arrays leaving extra strips of the crystal unaltered. -/
theorem array_trial (h3 : 3 ∣ b) (h : t * b ≤ side n)
    (trial : ∀ x : Sq (side n), hue (side_three n) x = 0 →
      ∃ C : Finset (Sq (side n)), ∃ U : Finset (Spins (Sq (side n))),
        C ⊆ box b x ∧ C.card = r ∧ (∀ y ∈ C, hue (side_three n) y = 0) ∧
        Covers (ex (side n)) (ey (side n)) C U ∧
        Attains (ex (side n)) (ey (side n)) Δ U (r + 1) ε) :
    ∃ X, Attains (ex (side n)) (ey (side n)) Δ X (volume n / 9 + t^2) ((t^2 : ℕ) * ε) := by
  let d := side_three n
  choose C U sub hc mono cover one using
    (fun i : Point t => trial (base (side n) b i) (base_colour d h3 i))
  have g : Stitch.Guarded (ex (side n)) (ey (side n)) (hue d) 0 univ C U := by
    refine ⟨fun i _ => mono i, ?_, fun i _ => cover i⟩
    intro i _ j _ hne
    exact Disjoint.mono (sub i) (sub j) (disjoint_boxes h hne)
  have out := Stitch.copies (hue_ex d) (hue_ey d) g
    (fun i _ => hc i) (fun i _ => one i)
  simpa only [volume, Point, card_univ, Fintype.card_prod, Fintype.card_fin, pow_two] using out

/-- A subsequence of the actual compatible periods tiles exactly, with one
additional particle per `3 b²` physical spin sites. -/
theorem exact_density (hb : 0 < b) (h3 : 3 ∣ b) (fit : Fits b r Δ ε) (N : ℕ) :
    ∃ n ≥ N, ∃ m : ℕ, 0 < m ∧ volume n = 3 * b^2 * m ∧
      ∃ X, Attains (ex (side n)) (ey (side n)) Δ X (volume n / 9 + m) (m * ε) := by
  obtain ⟨n₀, trial⟩ := fit
  let u := N + n₀ + 3
  let n := b * u - 3
  let t := 3 * u
  have hu := Nat.le_mul_of_pos_left u hb
  have hN : N ≤ n := by unfold n; unfold u at *; omega
  have hn : n₀ ≤ n := by unfold n; unfold u at *; omega
  have hside : t * b = side n := by
    have he : n + 3 = b * u := Nat.sub_add_cancel (by unfold u at *; omega)
    rw [side, he]
    unfold t
    ring
  have ht : 0 < t := by unfold t u; omega
  refine ⟨n, hN, t^2, pow_pos ht _, ?_, array_trial h3 hside.le (trial n hn)⟩
  rw [spin_volume, ← hside]
  ring

/-- The real-valued version for comparison to shifted energy density. -/
theorem positive_density (hb : 0 < b) (h3 : 3 ∣ b) (fit : Fits b r Δ ε) (N : ℕ) :
    ∃ n ≥ N, ∃ m : ℕ, (volume n : ℝ) ≤ (3 * (b : ℝ)^2) * m ∧
      ∃ X, Attains (ex (side n)) (ey (side n)) Δ X (volume n / 9 + m) (m * ε) := by
  obtain ⟨n, hn, m, _, he, trial⟩ := exact_density hb h3 fit N
  exact ⟨n, hn, m, by rw [he]; push_cast; exact le_rfl, trial⟩

/-- On every sufficiently large compatible period, filling only complete
slots still guarantees one additional particle per at most `12 b²` spins. -/
theorem uniform_density (hb : 0 < b) (h3 : 3 ∣ b) (fit : Fits b r Δ ε) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∃ m : ℕ, 0 < m ∧ volume n ≤ 12 * b^2 * m ∧
      ∃ X, Attains (ex (side n)) (ey (side n)) Δ X (volume n / 9 + m) (m * ε) := by
  obtain ⟨n₀, trial⟩ := fit
  refine ⟨n₀ + b, ?_⟩
  intro n hn
  let t := side n / b
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le hb).mpr (by unfold side; omega)
  have hf : t * b ≤ side n := Nat.div_mul_le_self _ _
  have hs : side n ≤ 2 * (t * b) := by
    have hdiv := Nat.mod_add_div (side n) b
    have hmod := Nat.mod_lt (side n) hb
    have hbt := Nat.le_mul_of_pos_left b ht
    rw [Nat.mul_comm b] at hdiv
    unfold t at *
    omega
  refine ⟨t^2, pow_pos ht _, ?_, array_trial h3 hf (trial n (by omega))⟩
  rw [spin_volume]
  calc
    3 * side n ^ 2 ≤ 3 * (2 * (t * b))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)
    _ = 12 * b^2 * t^2 := by ring

end Kagome.Endpoint.Density

