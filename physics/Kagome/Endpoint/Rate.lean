import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Kagome.Fixed.Packing

/-!
A quantitative comparison of two sets of attainable energies. The cut assumptions
are explicit. In each direction the inputs are branch weights and costs, not a
minimizing branch, convergence or a finite-size estimate. For inward transport
the destination cost is derived from a *list of cells* by exact repacking.
-/
set_option autoImplicit false
namespace Kagome.Endpoint
open Filter Topology
open Kagome.Fixed.Packing

/-- Cleared-denominator estimates for the branches indexed by shifts and colours.
Weights include the reciprocal number of shifts. Prices are energies of normalized
branches, with arbitrary dummy values on branches of weight zero. -/
structure Sweep (A B E ell : ℝ) (accept : ℝ → Prop) where
  n : ℕ
  w : Fin n → ℝ
  price : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ w i
  retained : ell - A * E ≤ ell * ∑ i, w i
  paid : ell * (∑ i, w i * price i) ≤ E * (ell + B)
  realize : ∀ i, 0 < w i → accept (price i)

theorem Sweep.select {A B E ell : ℝ} {accept : ℝ → Prop}
    (s : Sweep A B E ell accept) (he : 0 ≤ E) (hb : 0 ≤ B)
    (hl : 0 < ell) (h : A * E < ell) :
    ∃ y, accept y ∧ y * (ell - A * E) ≤ E * (ell + B) := by
  let den := ell - A * E
  let num := E * (ell + B)
  have hd : 0 < den := sub_pos.mpr h
  have hn : 0 ≤ num := mul_nonneg he (by linarith)
  have hw : 0 < ∑ i, s.w i :=
    pos_of_mul_pos_right (lt_of_lt_of_le hd s.retained) hl.le
  obtain ⟨j,hj,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw.ne'
  by_contra! no
  have strict (i : Fin s.n) (hp : 0 < s.w i) :
      s.w i * num < s.w i * s.price i * den := by
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (no (s.price i) (s.realize i hp)) hp
  have lt : (∑ i, s.w i) * num < (∑ i, s.w i * s.price i) * den := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j,hj,strict j (lt_of_le_of_ne (s.nonneg j) (Ne.symm hne))⟩
    rcases (s.nonneg i).eq_or_lt with z|p
    · simp [← z]
    · exact (strict i p).le
  have bad := mul_lt_mul_of_pos_left lt hl
  rw [← mul_assoc ell _ num, ← mul_assoc ell _ den] at bad
  have impossible := lt_of_le_of_lt (mul_le_mul_of_nonneg_right s.retained hn)
    (lt_of_lt_of_le bad (mul_le_mul_of_nonneg_right s.paid hd.le))
  exact (lt_irrefl (den * num)) (by simpa only [den,num,mul_comm] using impossible)

/-- Quantitative loss from normalization. -/
theorem Sweep.overhead {A B E ell H L t : ℝ} {accept : ℝ → Prop}
    (s : Sweep A B E ell accept) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : 0 ≤ E) (heH : E ≤ H) (hL : 0 < L) (ht : 0 < t)
    (hsize : L ≤ 2*t*ell) (hlarge : 2*A*H ≤ ell) :
    ∃ y, accept y ∧ y ≤ E + 4*t*H*(B+A*H)/L := by
  have hl : 0 < ell := pos_of_mul_pos_right (hL.trans_le hsize) (by positivity)
  have hae := mul_le_mul_of_nonneg_left heH ha
  have hd : A * E < ell := by linarith
  have hH : 0 ≤ H := he.trans heH
  have hd2 : L ≤ 4*t*(ell - A*E) := by
    calc
      _ ≤ 2*t*ell := hsize
      _ ≤ 2*t*(2*(ell - A*E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ = _ := by ring
  obtain ⟨y,hy,hs⟩ := s.select he hb hl hd
  refine ⟨y,hy,?_⟩
  have step : (y-E)*(ell-A*E) ≤ H*(B+A*H) := by
    calc
      _ ≤ E*(B+A*E) := by linarith
      _ ≤ H*(B+A*H) :=
        mul_le_mul heH (add_le_add_left hae _) (by positivity) hH
  rw [← sub_le_iff_le_add', le_div_iff₀ hL]
  by_cases hye : y-E ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hye hL.le).trans (by positivity)
  calc
    _ ≤ (y-E)*(4*t*(ell-A*E)) := mul_le_mul_of_nonneg_left hd2 (by linarith)
    _ = 4*t*((y-E)*(ell-A*E)) := by ring
    _ ≤ 4*t*(H*(B+A*H)) := mul_le_mul_of_nonneg_left step (by positivity)
    _ = _ := by ring

/-- A cell in a joint number sector with its separate minimum energy. -/
structure Cell where
  number : ℕ
  energy : ℝ

/-- The transplantation premise only has to handle the chosen sublist, after
the vacant rings have been counted. This does not assume its cost is small. -/
def Inward (L m : ℕ) (dest : Set ℝ) (price : ℝ) : Prop :=
  ∃ xs : List Cell,
    (xs.map Cell.number).sum = xs.length * cellRings L m + m ∧
    (∀ c ∈ xs, c.number ≤ 9 * cellRings L m) ∧
    (∀ c ∈ xs, 0 ≤ c.energy) ∧
    (xs.map Cell.energy).sum ≤ price ∧
    ∀ ys, Repacking m (slotSide m) (cellRings L m) (rings L)
      Cell.number Cell.energy xs ys → (ys.map Cell.energy).sum ∈ dest

theorem inward_realized {L m : ℕ} {dest : Set ℝ} {price : ℝ}
    (hm : 0 < m) (h : Inward L m dest price) :
    ∃ y ∈ dest, y ≤ price := by
  obtain ⟨xs,hx,hcap,hz,hcost,move⟩ := h
  have hpack := repack (L:=L) Cell.number Cell.energy zero_add
    (fun a b => add_le_add a b) hm hx hcap hz
  exact ⟨_,move _ hpack,hpack.cost_le.trans hcost⟩

/-- Infimum comparison uses one bounded trial, without assuming attainment. -/
structure BoundedTrials (H : ℝ) (S : Set ℝ) : Prop where
  lower : ∀ x ∈ S, 0 ≤ x
  cap : ∃ x ∈ S, x ≤ H-1

theorem BoundedTrials.low {H : ℝ} {S : Set ℝ} (s : BoundedTrials H S) :
    BddBelow S := ⟨0,s.lower⟩

theorem BoundedTrials.near {H L : ℝ} {S : Set ℝ} (s : BoundedTrials H S)
    (hl : 1 ≤ L) : ∃ x ∈ S, x ≤ H ∧ x ≤ sInf S + 1/L := by
  obtain ⟨y,hy,cap⟩ := s.cap
  have hL : 0 < L := by linarith
  have h : sInf S < sInf S + 1/L := lt_add_of_pos_right _ (by positivity)
  obtain ⟨x,hx,lt⟩ := exists_lt_of_csInf_lt ⟨y,hy⟩ h
  have one : 1/L ≤ 1 := (div_le_iff₀ hL).mpr (by linarith)
  exact ⟨x,hx,by linarith [csInf_le s.low hy],lt.le⟩

theorem compare_inf {A B H L t ell : ℝ} {src dest : Set ℝ} {accept : ℝ → Prop}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 1 ≤ L) (ht : 0 < t)
    (hsize : L ≤ 2*t*ell) (hlarge : 2*A*H ≤ ell)
    (s : BoundedTrials H src) (d : BoundedTrials H dest)
    (cut : ∀ e ∈ src, e ≤ H → Nonempty (Sweep A B e ell accept))
    (place : ∀ p, accept p → ∃ y ∈ dest, y ≤ p) :
    sInf dest ≤ sInf src + (1 + 4*t*H*(B+A*H))/L := by
  obtain ⟨e,he,heH,close⟩ := s.near hl
  obtain ⟨b⟩ := cut e he heH
  obtain ⟨p,hp,price⟩ := b.overhead ha hb (s.lower e he) heH
    (by linarith : 0 < L) ht hsize hlarge
  obtain ⟨y,hy,cheap⟩ := place p hp
  rw [add_div]
  linarith [csInf_le d.low hy]

/-- Opened states retain their cost. Inward branches supply a joint sector,
cell minima, and a way of realizing valid packings at the target size. -/
structure Cuts (A B H : ℝ) (m L : ℕ) (periodic plane : Set ℝ) : Prop where
  torus : BoundedTrials H periodic
  patch : BoundedTrials H plane
  outward : ∀ e ∈ periodic, e ≤ H → Nonempty (Sweep A B e L (· ∈ plane))
  inward : ∀ e ∈ plane, e ≤ H →
    Nonempty (Sweep A B e (cellSide L (slotSide m)) (Inward L m periodic))

noncomputable def rateConstant (A B H : ℝ) (m : ℕ) : ℝ := 1 + 4 * slotSide m * H * (B+A*H)

theorem Cuts.bound {A B H : ℝ} {m L : ℕ} {F P : Set ℝ}
    (c : Cuts A B H m L F P) (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 < m)
    (hs : 6 * slotSide m ≤ L)
    (hl : 2*A*H ≤ (cellSide L (slotSide m) : ℝ)) :
    |sInf F - sInf P| ≤ rateConstant A B H m / L := by
  have ht := slotSide_pos hm
  have t : 0 < (slotSide m : ℝ) := by exact_mod_cast ht
  have t1 : 1 ≤ (slotSide m : ℝ) := by exact_mod_cast ht
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have fit : (cellSide L (slotSide m) : ℝ) ≤ L := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ ht).trans (cellSide_fit ht).1
  have side : (L : ℝ) ≤ 2 * (slotSide m : ℝ) * cellSide L (slotSide m) := by
    rw [mul_assoc]
    exact_mod_cast cellSide_lower ht hs
  have simple : (L : ℝ) ≤ 2 * (slotSide m : ℝ) * L :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have fromP := compare_inf ha hb hL t side hl c.patch c.torus c.inward
    (fun _ => inward_realized hm)
  have fromF := compare_inf ha hb hL t simple (hl.trans fit) c.torus c.patch c.outward
    (fun p hp => ⟨p,hp,le_rfl⟩)
  unfold rateConstant
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

/-- The large-size condition on the slot is automatic. -/
theorem eventual_size {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ∀ᶠ L : ℕ in atTop, 6 * slotSide m ≤ L ∧ u ≤ (cellSide L (slotSide m) : ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt u
  have ht := slotSide_pos hm
  filter_upwards [eventually_ge_atTop (6*slotSide m),
    eventually_ge_atTop (2*(slotSide m*N))] with L hl big
  refine ⟨hl,hN.le.trans ?_⟩
  exact_mod_cast Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_left (big.trans (cellSide_lower ht hl)) (by decide : 0 < 2)) ht

theorem rate_and_limit {m : ℕ} {A B H : ℝ} {L : ℕ → ℕ}
    {F : ℕ → Set ℝ} {P : Set ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 < m) (hL : Tendsto L atTop atTop)
    (hc : ∀ᶠ n in atTop, Cuts A B H m (L n) (F n) P) :
    (∀ᶠ n in atTop, |sInf (F n) - sInf P| ≤ rateConstant A B H m / L n) ∧
    Tendsto (fun n => sInf (F n)) atTop (𝓝 (sInf P)) := by
  have rate : ∀ᶠ n in atTop, |sInf (F n) - sInf P| ≤ rateConstant A B H m / L n := by
    filter_upwards [hc,hL.eventually (eventual_size hm (2*A*H))] with n h g
    exact h.bound ha hb hm g.1 g.2
  refine ⟨rate,?_⟩
  have small : Tendsto (fun n => rateConstant A B H m / (L n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
  have up := (tendsto_const_nhds (x:=sInf P)).add small
  have lo := (tendsto_const_nhds (x:=sInf P)).sub small
  rw [add_zero] at up
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
  · filter_upwards [rate] with n hn
    linarith [(abs_le.mp hn).1]
  · filter_upwards [rate] with n hn
    linarith [(abs_le.mp hn).2]

end Kagome.Endpoint
