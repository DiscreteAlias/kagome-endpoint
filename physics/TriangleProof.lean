import Kagome.Endpoint.Realize
import evaluations.RowsTriangle
import evaluations.PairsTriangle

/-!
First instantiate the physical construction using the 10,026-row input
alone. Neither evaluation of the mobile coefficient vector is imported.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Witness
open Variational Certificate Certificate.Evaluated Filter Topology

theorem small_verified : Closed small :=
  close small_agreement Exterior.triangle_support triangle_direct triangle_exteriors

def triangle_state (k : ℕ) : RowRealization Packed.triangle k :=
  Tile.realize small_verified k

theorem triangle_patch {k : ℕ} (hk : 0 < k) (Δ : ℝ) :
    packetPrice small Δ k ∈ plane 1 Δ :=
  ⟨Tile.patch small_verified small_positive hk Δ⟩

theorem triangle_xxz {Δ : ℝ} (hΔ : -(1/2) ≤ Δ) :
    bulkWidth Δ ≤ ε 1 Δ ∧
    ε 1 Δ ≤ (294879902976 + Δ * 88979020992) / (2 * 1166637505392) := by
  obtain ⟨a,b⟩ := Tile.from_sheet small_verified small_positive hΔ
  refine ⟨a,?_⟩
  unfold price at b
  rw [small_data.2.1,small_data.2.2.1,small_data.2.2.2] at b
  push_cast at b
  exact b

theorem triangle_upper :
    bulkWidth 1 ≤ ε 1 1 ∧ ε 1 1 ≤ 444281162/2700549781 ∧
      (444281162/2700549781 : ℝ) < 1/6 :=
  upper_small (Eventually.of_forall fun k => ⟨Tile.realize_sheet small_verified k⟩)

#print axioms small_verified
#print axioms triangle_state
#print axioms triangle_patch
#print axioms triangle_xxz
#print axioms triangle_upper
#check triangle_state
#check triangle_upper
end Kagome.Endpoint.Witness
