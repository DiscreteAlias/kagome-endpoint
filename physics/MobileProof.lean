import Kagome.Endpoint.Realize
import evaluations.RowsMobile
import evaluations.PairsMobile

/-! The 600,000-row proof. Each physical state is defined directly on spin
configurations, including all exterior bonds. The only native computations
used here are the two finite checks of the mobile coefficients. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Witness
open Variational Certificate Certificate.Evaluated Filter Topology

theorem large_verified : Closed large :=
  close large_agreement Exterior.mobile_support mobile_direct mobile_exteriors

def mobile_state (k : ℕ) : RowRealization Packed.mobile k :=
  Tile.realize large_verified k

theorem mobile_patch {k : ℕ} (hk : 0 < k) (Δ : ℝ) :
    packetPrice large Δ k ∈ plane 1 Δ :=
  ⟨Tile.patch large_verified large_positive hk Δ⟩

theorem mobile_xxz {Δ : ℝ} (hΔ : -(1/2) ≤ Δ) :
    bulkWidth Δ ≤ ε 1 Δ ∧
    ε 1 Δ ≤ (9055099028791680 + Δ * 2839598983287344) / (2 * 46655963626839540) := by
  obtain ⟨a,b⟩ := Tile.from_sheet large_verified large_positive hΔ
  refine ⟨a,?_⟩
  unfold price at b
  rw [large_data.2.1,large_data.2.2.1,large_data.2.2.2] at b
  push_cast at b
  exact b

theorem mobile_upper :
    bulkWidth 1 ≤ ε 1 1 ∧ ε 1 1 ≤ 36264323207558/284487583090485 ∧
      (36264323207558/284487583090485 : ℝ) < 51/400 :=
  upper_large (Eventually.of_forall fun k => ⟨Tile.realize_sheet large_verified k⟩)

/-- A single finite packet suffices for the strict bound. -/
theorem mobile_fixed : bulkWidth 1 < 51/400 :=
  bulk_28208 (Tile.realize_sheet large_verified 28208)

/-- The same packet controls the finite-volume infimum on every sufficiently
large compatible torus. This conclusion does not use the convergence rate. -/
theorem mobile_eventually :
    ∀ᶠ n in atTop, finiteWidth n 1 ≤ E n 1 1 ∧ E n 1 1 < 51/400 := by
  have hp := fixed_packet_bounds (Δ:=1) (by norm_num) large_positive
    (by decide : 0 < 28208) (Tile.realize_sheet large_verified 28208)
  have hlt : packetPrice large 1 28208 < 51/400 := (threshold (by decide)).mpr le_rfl
  exact hp.2.mono fun _ a => ⟨a.1,a.2.trans_lt hlt⟩

#print axioms large_verified
#print axioms mobile_state
#print axioms mobile_patch
#print axioms mobile_xxz
#print axioms mobile_upper
#print axioms mobile_fixed
#print axioms mobile_eventually
#check mobile_state
#check mobile_xxz
#check mobile_upper
#check mobile_fixed
#check mobile_eventually
end Kagome.Endpoint.Witness
