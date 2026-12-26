import Kagome.Endpoint.TileExpand
import Kagome.Endpoint.TileDiag

/-! Orthogonality of the translated components gives the exact physical norm. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
noncomputable section
namespace Kagome.Endpoint.Tile
open Spin Finset Variational Certificate
open Plateau (Spins)
open RingGeometry
open scoped Classical ComplexConjugate

open Certificate.Packet
variable {C : Finset Pos} {B : Finset BondKey} {s : Sheet} {w v : List Token}

theorem gram_vector (ha : bridges w ⊆ B) (hb : bridges v ⊆ B) :
    localBra (support C B) (vector C w) (vector C v) = (rowGram C w v : ℂ) := by
  rw [vector,vector,pairing ha hb]
  simp only [modes,dot_basis,rowGram]

private theorem anchors_diag (k : ℕ) (d : ℤ) :
    ((anchors k).map (fun a =>
      ((anchors k).map fun b => if a = b then d else 0).sum)).sum = d * k * k := by
  rw [← square_norm k d]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [← List.sum_toFinset (fun b => if a = b then d else 0) (anchors_nodup k)]
  rw [sum_eq_single_of_mem a (List.mem_toFinset.mpr ha)
    (fun b _ h => if_neg (Ne.symm h)),if_pos rfl]

abbrev rows (s : Sheet) := Replay.decoded s.tree
abbrev chart (s : Sheet) (k : ℕ) := domain (rows s) k
abbrev rim (s : Sheet) (k : ℕ) := edges (rows s) k
def physical (s : Sheet) (k : ℕ) := packet (chart s k) (rows s) k

theorem norm_exact (h : ExactColumns s) (k : ℕ) :
    weightD (support (chart s k) (rim s k)) (physical s k) =
      scale (chart s k) * (k:ℝ) * k * rowNorm s.tree := by
  have hx : localBra (support (chart s k) (rim s k)) (physical s k) (physical s k) =
      (allPairs (rows s) k (rowGram (chart s k)) : ℂ) :=
    expand (bi_bra _) _ fun _ hw _ hv => gram_vector
      (bridge_subset_edges hw) (bridge_subset_edges hv)
  have eq := aggregate (rows s) k (chart s k)
    (fun a b => if a = b then (rowNorm s.tree : ℤ) else 0) (rowGram (chart s k))
    (fun _ ha _ hb => rowGram_sum h (domain_fits _ ha) (domain_fits _ hb))
  dsimp only at eq
  rw [weightD,hx,Complex.intCast_re,eq,anchors_diag]
  push_cast
  ring
end Kagome.Endpoint.Tile
