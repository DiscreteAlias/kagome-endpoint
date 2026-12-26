import Kagome.Endpoint.CellEnergy
import Kagome.Endpoint.CellGeometry
import Kagome.Endpoint.CellArray

/-! Reverse transport and quantitative convergence for the periodic spin problem. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint
open Spin Finset Variational Filter Topology LocalSpin Convergence
open Kagome.Fixed.Packing (cellSide cellSide_compatible slotSide slotSide_pos)
open CellReturn (width)
variable {n m : ℕ} {Δ : ℝ}

theorem reverse_cells (hm : 0 < m) (hΔ : -(1/2) ≤ Δ) (h : 0 < width n m) :
    Split n m Δ := by
  unfold Split
  dsimp only
  filter_upwards with i
  intro dvd b a ξ ready
  let d := side_three i
  have le : width n m ≤ side i := Nat.le_of_dvd (by unfold side; omega) dvd
  obtain ⟨I,x,u,C,S,hc,cover,card,small,eq,g,hs⟩ :=
    CellGeometry.partition d h (cellSide_compatible _ _) dvd ready
  let U := fun j => S.image (siteMap (x j))
  have apart : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → Apart (ex (side i)) (ey (side i)) (U j) (U k) := by
    intro j hj k hk ne
    exact separate (hue d) (hue_ex d) (hue_ey d) (g.cover j hj) (g.cover k hk)
      (g.disjoint j hj k hk ne) (fun z hz w hw => (g.mono j hj z hz).trans (g.mono k hk w hw).symm)
  obtain ⟨k,p,count,low,att⟩ := CellEnergy.split Δ apart hs
    ((decode_mass ξ).trans ready.normalized) (decode_sector ξ ready.number)
  exact CellReturn.inward d hm hΔ le hc cover card small I x k p
    (count.trans (congrArg (· + m) eq.symm)) low att

theorem eventual_split (hm : 0 < m) (hΔ : -(1/2) ≤ Δ) :
    ∀ᶠ n in atTop, Split n m Δ := by
  filter_upwards [side_tends.eventually (eventually_ge_atTop (3 * slotSide m))] with n h
  apply reverse_cells hm hΔ
  exact Nat.mul_pos (by decide) (Nat.div_pos h (Nat.mul_pos (by decide) (slotSide_pos hm)))

def convergenceConstant (m : ℕ) (Δ : ℝ) : ℝ :=
  rateConstant (loss (badConstant Δ) (ambiguityConstant Δ 18))
    (overhead (badConstant Δ) (ambiguityConstant Δ 18) (bound Δ)) (cap m Δ) m

theorem fixed_excess_rate (hm : 0 < m) (hΔ : -(1/2) < Δ) :
    ∀ᶠ n in atTop, |E n m Δ - ε m Δ| ≤ convergenceConstant m Δ / side n :=
  two_sided_of_split hm hΔ (eventual_split hm hΔ.le)

theorem heisenberg_rate (m : ℕ) (hm : 0 < m) :
    ∀ᶠ n in atTop, |E n m 1 - ε m 1| ≤ convergenceConstant m 1 / side n :=
  fixed_excess_rate hm (by norm_num)

end Kagome.Endpoint
