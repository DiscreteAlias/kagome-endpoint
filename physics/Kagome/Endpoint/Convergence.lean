import Kagome.Endpoint.Embed
import Kagome.Endpoint.Localization

/-!
# Fixed excess from local estimates and physical branch transport

The variational sets, the number sectors and the plane witnesses are those
of `Physical`. We build a finite trial with two occupied spins per selected
ring and complete its background on every sufficiently large torus. Its cost is m(2+Δ),
which gives a common bound on both infima.

`Representative` describes a realization of one attainable energy by a
normalized occupation wave in the local model. `Outward` and `Return`
specify what must be proved about physical transport of its projected
branches. The auxiliary torus for a return may depend on the trial.
`fixed_excess` derives both the quantitative bound and convergence.
`tendsto_of_opening` needs only the outward input for convergence.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Convergence

open Finset Filter Topology
open Variational (side volume spin_volume Plane east north eastStep northStep
  ringSites ring_covers weightD localBra)
open Plateau (Spins)
open Kagome.Fixed.Packing (rings cellSide slotSide)
open Kagome.Fixed.Projection (Colour)
open Kagome.Fixed.Projection.Torus (Vertex model Edge grid endpoint colour)
open Localization

variable {m n M ℓ : ℕ} {Δ e B X C H : ℝ}

/-! ## A common trial bound -/

/-- The centres (j,j) for 0 ≤ j < m all have colour zero. -/
def centres (m : ℕ) : Finset Plane := (range m).image fun j : ℕ => ((j : ℤ), (j : ℤ))

def support (m : ℕ) : Finset (Spins Plane) :=
  (centres m).image east ∪ (centres m).image north

theorem centre_count (m : ℕ) : (centres m).card = m := by
  unfold centres
  rw [card_image_of_injective, card_range]
  intro i j eq
  have hij : (i : ℤ) = (j : ℤ) := congrArg Prod.fst eq
  exact_mod_cast hij

theorem support_count (m : ℕ) : (support m).card = (centres m).card + m := by
  have dis : Disjoint ((centres m).image east) ((centres m).image north) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    obtain ⟨y, _, eq⟩ := mem_image.mp hj
    cases eq
  have ei : Function.Injective (east : Plane → Spins Plane) := by
    intro x y h
    exact Sum.inl.inj h
  have ni : Function.Injective (north : Plane → Spins Plane) := by
    intro x y h
    exact Sum.inl.inj (Sum.inr.inj h)
  rw [support, card_union_of_disjoint dis, card_image_of_injective _ ei,
      card_image_of_injective _ ni, centre_count]

theorem ket_weight (S : Finset (Spins Plane)) : weightD S (Spin.ket S) = 1 := by
  unfold weightD localBra
  rw [sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl _))]
  · simp [Spin.ket_at]
  · intro t _ ht
    simp [Spin.ket, ht]

/-- Energy of the finite two-site trial. The exact cost is computed below. -/
def trialCost (m : ℕ) (Δ : ℝ) : ℝ :=
  ((centres m).card + m : ℕ) +
    ∑ f ∈ faces (support m), value (support m) (Spin.ket (support m)) Δ f

/-- Two ring sites per replaced centre give exactly m extra particles. -/
def trial (m : ℕ) (Δ : ℝ) : Patch m Δ (trialCost m Δ) where
  C := centres m
  S := support m
  p := Spin.ket (support m)
  mono := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    exact sub_self _
  cover := by
    intro i hi
    rcases mem_union.mp hi with h | h <;> obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    · exact ring_covers eastStep northStep x hx _ (by simp [ringSites])
    · exact ring_covers eastStep northStep x hx _ (by simp [ringSites])
  supported := by
    intro t ht
    by_cases h : t = support m
    · subst t; exact Subset.refl _
    · exact (ht (if_neg h)).elim
  sector := by
    intro t h
    exact if_neg (show t ≠ support m from fun eq => h ((congrArg Finset.card eq).trans (support_count m)))
  pos := by rw [ket_weight]; exact zero_lt_one
  energy := by rw [ket_weight, mul_one, div_one, trialCost]

def cap (m : ℕ) (Δ : ℝ) : ℝ := trialCost m Δ + 1

/-! ## Closed expression for the common trial cap -/

private theorem no_hop (S : Finset (Spins Plane)) {i j : Spins Plane} (ne : i ≠ j) :
    localBra S (Spin.raise i (Spin.ket S)) (Spin.raise j (Spin.ket S)) = 0 := by
  unfold localBra
  apply sum_eq_zero
  intro t _
  by_cases hi : i ∈ t
  · simp [Spin.raise_apply, hi]
  by_cases h : insert i t = S
  · have notEq : insert j t ≠ S := by
      intro he
      have hm : i ∈ insert j t := (he.trans h.symm).symm ▸ mem_insert_self i t
      exact hi ((mem_insert.mp hm).resolve_left ne)
    simp [Spin.raise_apply, Spin.ket, notEq]
  · simp [Spin.raise_apply, Spin.ket, h]

private theorem diagonal_bond (S : Finset (Spins Plane)) {i j : Spins Plane} (ne : i ≠ j) :
    Variational.localBond S (Spin.ket S) Δ i j = if i ∈ S ∧ j ∈ S then Δ else 0 := by
  have hn : localBra S (Spin.number i (Spin.ket S)) (Spin.number j (Spin.ket S)) =
      if i ∈ S ∧ j ∈ S then 1 else 0 := by
    unfold localBra
    rw [sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl _))]
    · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [Spin.number_apply, Spin.ket_at, hi, hj]
    · intro t _ ht
      simp [Spin.number_apply, Spin.ket, ht]
  rw [Variational.localBond, no_hop S ne.symm, no_hop S ne, hn]
  split <;> simp

private def charged (m : ℕ) := (centres m).image fun z => (z, false)

private theorem down_separate (m : ℕ) (z : Plane) :
    ¬ (z + northStep ∈ centres m ∧ z + eastStep ∈ centres m) := by
  rintro ⟨hy, hx⟩
  obtain ⟨j, _, hj⟩ := mem_image.mp hy
  obtain ⟨k, _, hk⟩ := mem_image.mp hx
  simp [Prod.ext_iff, eastStep, northStep] at hj hk
  omega

private theorem trial_face (m : ℕ) (Δ : ℝ) (f : Plateau.Cells Plane) :
    value (support m) (Spin.ket (support m)) Δ f =
      if f ∈ charged m then Δ else 0 := by
  obtain ⟨a, b, c⟩ := Plateau.all_different eastStep northStep f
  rw [value, diagonal_bond _ a, diagonal_bond _ b, diagonal_bond _ c]
  rcases f with ⟨z, i⟩
  cases i
  · simp [Plateau.first, Plateau.second, Plateau.third, charged, support, east, north]
  · simp [Plateau.first, Plateau.second, Plateau.third, charged, support, east, north,
      down_separate m z]

/-- Each selected centre contributes exactly one occupied bond, on the up
triangle. The two consecutive occupied ring sites cost two field units. -/
theorem trialCost_eq (m : ℕ) (Δ : ℝ) : trialCost m Δ = m * (2 + Δ) := by
  have sub : charged m ⊆ faces (support m) := by
    intro f hf
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hf
    exact mem_biUnion.mpr ⟨east z, mem_union_left _ (mem_image_of_mem _ hz), mem_insert_self _ _⟩
  have hc : (charged m).card = m := by
    unfold charged
    rw [card_image_of_injective, centre_count]
    exact fun _ _ he => congrArg Prod.fst he
  unfold trialCost
  rw [← sum_subset sub (by intro f _ h; rw [trial_face, if_neg h]),
      sum_congr rfl (g := fun _ => Δ) (by intro f h; rw [trial_face, if_pos h]),
      sum_const, nsmul_eq_mul, hc, centre_count]
  push_cast
  ring

theorem cap_eq (m : ℕ) (Δ : ℝ) : cap m Δ = m * (2 + Δ) + 1 := by
  rw [cap, trialCost_eq]

theorem plane_nonempty (m : ℕ) (Δ : ℝ) : (plane m Δ).Nonempty :=
  ⟨trialCost m Δ, ⟨trial m Δ⟩⟩

theorem plane_bounds (m : ℕ) (hΔ : -(1/2) ≤ Δ) :
    0 ≤ ε m Δ ∧ ε m Δ ≤ m * (2 + Δ) := by
  have lower : ∀ y ∈ plane m Δ, 0 ≤ y := fun _ h => plane_nonneg hΔ h
  refine ⟨le_csInf (plane_nonempty m Δ) lower, ?_⟩
  rw [← trialCost_eq]
  exact csInf_le (show BddBelow (plane m Δ) from ⟨0, lower⟩)
    (show trialCost m Δ ∈ plane m Δ from ⟨trial m Δ⟩)

theorem periodic_bounds (m : ℕ) (hΔ : -(1/2) ≤ Δ) :
    ∀ᶠ n in atTop, 0 ≤ E n m Δ ∧ E n m Δ ≤ m * (2 + Δ) := by
  rw [← trialCost_eq]
  exact (trial m Δ).eventually_bounds hΔ

theorem plane_trials (m : ℕ) (hΔ : -(1/2) ≤ Δ) :
    BoundedTrials (cap m Δ) (plane m Δ) :=
  ⟨fun _ he => plane_nonneg hΔ he, trialCost m Δ, ⟨trial m Δ⟩, by simp [cap]⟩

theorem periodic_trials (m : ℕ) (hΔ : -(1/2) ≤ Δ) :
    ∀ᶠ n in atTop, BoundedTrials (cap m Δ) (periodic n m Δ) := by
  filter_upwards [(trial m Δ).eventually_periodic] with n he
  exact ⟨fun _ h => periodic_nonneg hΔ h, trialCost m Δ, he, by simp [cap]⟩

/-- The upper-limit comparison holds without any local probabilistic estimate. -/
theorem upper_limit (m : ℕ) (hΔ : -(1/2) ≤ Δ) :
    limsup (fun n => E n m Δ) atTop ≤ ε m Δ :=
  limsup_E_le hΔ (plane_nonempty m Δ)

/-! ## Physical hypotheses at one attainable cost -/

/-- On the compatible sides the lattice ring count agrees with the
periodic definition using the number of spin sites. -/
theorem ring_count (n : ℕ) : rings (side n) = volume n / 9 := by
  rw [rings, spin_volume, pow_two]
  omega

def loss (B X : ℝ) := 18 * B + X
def overhead (B X C : ℝ) := 54 + 36 * C * loss B X

/-- A representative at excess m and grid period ℓ. The local operator
may depend on the trial. Only its quadratic form bound needs to be uniform. -/
structure Representative (M ℓ m : ℕ) (B X C e : ℝ) where
  K : Local M
  ψ : Wave M
  inputs : Inputs K ψ ℓ B X
  sector : Sector (rings M + m) ψ
  cost : energy K ψ = e
  uniform : K.C ≤ C

/-- Facts available to a transport proof for a normalized projected wave. -/
structure Ready (ℓ m : ℕ) (b : Vertex M) (a : Colour) (ξ : Wave M) : Prop where
  normalized : mass ξ = 1
  number : Sector (rings M + m) ξ
  selected : ∀ s, ξ s ≠ 0 → (model ℓ b).P s a

theorem Ready.empty_bridge {b : Vertex M} {a : Colour} {ξ : Wave M}
    (h : Ready ℓ m b a ξ) {s : Sample M} {x : Vertex M} {j : Edge M}
    (hs : ξ s ≠ 0) (hx : grid ℓ b x) (hi : x = j.1 ∨ x = endpoint j)
    (left : colour j.1 ≠ a) (right : colour (endpoint j) ≠ a) : s j = false := by
  apply Kagome.Fixed.Projection.Geometry.P_empty_edge (h.selected s hs) (x := x) hx hi
  intro y hy
  rcases hy with rfl | rfl
  · exact left
  · exact right

namespace Representative

variable (r : Representative M ℓ m B X C e)

def branch (b : Vertex M) (a : Colour) : Wave M := unitize (cut ℓ b a r.ψ)

theorem ready (b : Vertex M) (a : Colour) (hp : 0 < mass (cut ℓ b a r.ψ)) :
    Ready ℓ m b a (r.branch b a) :=
  ⟨unit_mass hp, branch_sector r.sector ℓ b a, fun _ hs => (branch_support hs).2⟩

/-- Only the actual selected waves need to be moved. The premise gives
their norm, number eigenvalue and support, with no energy comparison. -/
def Transport (accept : ℝ → Prop) : Prop :=
  ∀ b a, Ready ℓ m b a (r.branch b a) → accept (energy r.K (r.branch b a))

/-- This is where the estimate uniform in the auxiliary side is used. -/
def sweep (hB : 0 ≤ B) (hX : 0 ≤ X) {accept : ℝ → Prop} (move : r.Transport accept) :
    Sweep (loss B X) (overhead B X C) e ℓ accept := by
  have h := r.inputs.sweep (accept := accept) (fun b a hp => move b a (r.ready b a hp))
  rw [r.cost] at h
  have he : 0 ≤ e := (energy_nonneg r.K r.ψ).trans_eq r.cost
  have nonneg : 0 ≤ loss B X := by unfold loss; positivity
  refine { h with paid := h.paid.trans ?_ }
  apply mul_le_mul_of_nonneg_left _ he
  have bound := mul_le_mul_of_nonneg_right r.uniform nonneg
  unfold overhead
  unfold loss at bound ⊢
  linarith

end Representative

/-! ## Two directions of transport -/

/-- Opening a torus uses one grid cell of side equal to the torus side. -/
def Outward (n m : ℕ) (Δ B X C H : ℝ) : Prop :=
  ∀ e ∈ periodic n m Δ, e ≤ H →
    ∃ r : Representative (side n) (side n) m B X C e, r.Transport (· ∈ plane m Δ)

/-- The auxiliary side is chosen after the finite change. The transport
obligation here supplies the joint cell numbers, energies and realizability
of the selected cells. It does not require a cheap branch or convergence. -/
def Return (n m : ℕ) (Δ B X C H : ℝ) : Prop :=
  ∀ e ∈ plane m Δ, e ≤ H →
    ∃ i : ℕ, e ∈ periodic i m Δ ∧
      ∃ r : Representative (side i) (cellSide (side n) (slotSide m)) m B X C e,
        r.Transport (Inward (side n) m (periodic n m Δ))

/-- A version with all four constants explicit, permitting a better cap
from a different trial. The input cap is needed only for the plane. -/
theorem fixed_excess_of_cap (hm : 0 < m) (hΔ : -(1/2) ≤ Δ)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (trialBound : ∃ e ∈ plane m Δ, e ≤ H - 1)
    (out : ∀ᶠ n in atTop, Outward n m Δ B X C H)
    (back : ∀ᶠ n in atTop, Return n m Δ B X C H) :
    (∀ᶠ n in atTop, |E n m Δ - ε m Δ| ≤
      rateConstant (loss B X) (overhead B X C) H m / side n) ∧
    Tendsto (fun n => E n m Δ) atTop (𝓝 (ε m Δ)) := by
  have ha : 0 ≤ loss B X := by unfold loss; positivity
  have hb : 0 ≤ overhead B X C := by unfold overhead; positivity
  apply conditional_fixed_excess ha hb hm
  obtain ⟨e, ⟨w⟩, he⟩ := trialBound
  filter_upwards [out, back, w.eventually_periodic] with n h₁ h₂ hw
  refine ⟨⟨fun _ h => periodic_nonneg hΔ h, e, hw, he⟩,
    ⟨fun _ h => plane_nonneg hΔ h, e, ⟨w⟩, he⟩, ?_, ?_⟩
  · intro y hy low
    obtain ⟨r, move⟩ := h₁ y hy low
    exact ⟨r.sweep hB hX move⟩
  · intro y hy low
    obtain ⟨_, _, r, move⟩ := h₂ y hy low
    exact ⟨r.sweep hB hX move⟩

/-- Fixed positive excess for every sufficiently large compatible side.
The common trial cap, projection costs, normalization and rate are derived. -/
theorem fixed_excess (hm : 0 < m) (hΔ : -(1/2) ≤ Δ)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (out : ∀ᶠ n in atTop, Outward n m Δ B X C (cap m Δ))
    (back : ∀ᶠ n in atTop, Return n m Δ B X C (cap m Δ)) :
    (∀ᶠ n in atTop, |E n m Δ - ε m Δ| ≤
      rateConstant (loss B X) (overhead B X C) (cap m Δ) m / side n) ∧
    Tendsto (fun n => E n m Δ) atTop (𝓝 (ε m Δ)) :=
  fixed_excess_of_cap hm hΔ hB hX hC (plane_trials m hΔ).cap out back


/-! ## Which direction needs repacking? -/

/-- The lower bound on the periodic energy uses only the one-cell opening.
The factor t in the two-sided estimate can therefore be set to one here. -/
theorem opening_bound (hΔ : -(1/2) ≤ Δ)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (out : ∀ᶠ n in atTop, Outward n m Δ B X C (cap m Δ)) :
    ∀ᶠ n in atTop, ε m Δ ≤ E n m Δ +
      (1 + 4 * cap m Δ * (overhead B X C + loss B X * cap m Δ)) / side n := by
  have ha : 0 ≤ loss B X := by unfold loss; positivity
  have hb : 0 ≤ overhead B X C := by unfold overhead; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * loss B X * cap m Δ)
  filter_upwards [out, periodic_trials m hΔ, side_tends.eventually (eventually_ge_atTop N)]
    with n openTrial bounds big
  have hL : 1 ≤ (side n : ℝ) := by exact_mod_cast (show 1 ≤ side n by unfold side; omega)
  have large : 2 * loss B X * cap m Δ ≤ side n := hN.le.trans (by exact_mod_cast big)
  rw [← mul_one (4 : ℝ)]
  apply compare_inf (accept := (· ∈ plane m Δ)) ha hb hL zero_lt_one
    (by linarith : (side n : ℝ) ≤ 2 * 1 * side n) large bounds (plane_trials m hΔ)
  · intro e he low
    obtain ⟨r, move⟩ := openTrial e he low
    exact ⟨r.sweep hB hX move⟩
  · exact fun y hy => ⟨y, hy, le_rfl⟩

/-- Qualitative convergence needs only the outward localization and
transport input. The upper bound uses a fixed near-optimal patch and
its eventual embedding, with no diameter bound uniform over trials. -/
theorem tendsto_of_opening (hΔ : -(1/2) ≤ Δ)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (out : ∀ᶠ n in atTop, Outward n m Δ B X C (cap m Δ)) :
    Tendsto (fun n => E n m Δ) atTop (𝓝 (ε m Δ)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have small : Tendsto (fun n => (1 + 4 * cap m Δ *
        (overhead B X C + loss B X * cap m Δ)) / (side n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp side_tends)
    filter_upwards [opening_bound hΔ hB hX hC out,
      small.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hn hsmall
    linarith
  · exact fun _ ha => eventually_E_lt hΔ (plane_nonempty m Δ) ha

/-- An alternative return hypothesis entirely on periodic inputs. A large
multiple of the target cell side can be selected after the source is fixed. -/
def PeriodicReturn (n m : ℕ) (Δ B X C H : ℝ) : Prop :=
  let t := cellSide (side n) (slotSide m)
  ∀ᶠ i in atTop, t ∣ side i → ∀ e ∈ periodic i m Δ, e ≤ H →
    ∃ r : Representative (side i) t m B X C e, r.Transport (Inward (side n) m (periodic n m Δ))

theorem return_of_periodic (ht : 0 < cellSide (side n) (slotSide m))
    (h : PeriodicReturn n m Δ B X C H) : Return n m Δ B X C H := by
  intro e he low
  obtain ⟨w⟩ := he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and w.eventually_periodic)
  let t := cellSide (side n) (slotSide m)
  let i := t * (N+3) - 3
  have htN : N+3 ≤ t * (N+3) := Nat.le_mul_of_pos_left _ ht
  have hi : N ≤ i := by unfold i; omega
  have hd : t ∣ side i := by
    rw [side, show i + 3 = t * (N+3) by unfold i; omega]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨move, hp⟩ := hN i hi
  exact ⟨i, hp, move hd e hp low⟩

theorem fixed_excess_periodic (hm : 0 < m) (hΔ : -(1/2) ≤ Δ)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (out : ∀ᶠ n in atTop, Outward n m Δ B X C (cap m Δ))
    (back : ∀ᶠ n in atTop, PeriodicReturn n m Δ B X C (cap m Δ)) :
    (∀ᶠ n in atTop, |E n m Δ - ε m Δ| ≤
      rateConstant (loss B X) (overhead B X C) (cap m Δ) m / side n) ∧
    Tendsto (fun n => E n m Δ) atTop (𝓝 (ε m Δ)) := by
  apply fixed_excess hm hΔ hB hX hC out
  filter_upwards [back, side_tends.eventually (eventual_size hm 1)] with n hn hsize
  apply return_of_periodic _ hn
  exact_mod_cast (lt_of_lt_of_le zero_lt_one hsize.2)


end Kagome.Endpoint.Convergence
