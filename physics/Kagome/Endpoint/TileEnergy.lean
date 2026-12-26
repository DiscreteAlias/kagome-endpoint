import Kagome.Endpoint.TileVectorBlocks
import Kagome.Endpoint.TileJoin
import Kagome.Endpoint.TileNorm

/-! Physical energy of the signed superposition.
The two forms use the same state at every anisotropy. -/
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

abbrev Form := Conf → PatchState → PatchState → Spins Plane → Spins Plane → Spins Plane → ℂ
def sumSides (C : Finset Pos) (B : Finset BondKey) (op : Form)
    (p q : PatchState) : ℂ :=
  ∑ z ∈ C, ∑ i : Fin 6, op (support C B) p q (ring z i) (ring z (next i)) (edge z i)

theorem additiveK (S : Conf) (i j k : Spins Plane) :
    Bi (fun p q => pairK S p q i j k) := by
  constructor <;> intro p q r <;>
    simp only [pairK,map_add,(bi_bra S).left,(bi_bra S).right] <;> ring

theorem additiveD (S : Conf) (i j k : Spins Plane) :
    Bi (fun p q => pairD S p q i j k) := by
  constructor <;> intro p q r <;>
    simp only [pairD,map_add,(bi_bra S).left,(bi_bra S).right] <;> ring

theorem bi_sides (C : Finset Pos) (B : Finset BondKey) (op : Form)
    (add : ∀ S i j k, Bi (fun p q => op S p q i j k)) :
    Bi (sumSides C B op) := by
  constructor
  · intro p q r
    simp only [sumSides,(add _ _ _ _).left,sum_add_distrib]
  · intro p q r
    simp only [sumSides,(add _ _ _ _).right,sum_add_distrib]

theorem physical_energy {C : Finset Pos} {B : Finset BondKey} (h : Internal C B)
    (p : PatchState) (Δ : ℝ) (hs : Sector ((centres C).card+1) p) :
    2 * unscaled (centres C) (support C B) p Δ =
    (sumSides C B pairK p p).re + Δ * (sumSides C B pairD p p).re := by
  rw [cost_sides h p Δ hs]
  simp only [sideCost, localCost_pairs, sumSides, Complex.re_sum, sum_add_distrib, mul_sum]

variable {C : Finset Pos} {B : Finset BondKey} {s : Sheet} {w v : List Token}

theorem sumK_vector (ha : bridges w ⊆ B) (hb : bridges v ⊆ B) :
    sumSides C B pairK (vector C w) (vector C v) = (totalPair C kineticFace w v : ℂ) := by
  unfold sumSides totalPair
  simp only [Int.cast_sum]
  refine sum_congr rfl ?_
  intro z hz
  exact sum_congr rfl fun i _ => pairK_vector hz ha hb i

theorem sumD_vector (ha : bridges w ⊆ B) (hb : bridges v ⊆ B) :
    sumSides C B pairD (vector C w) (vector C v) = (totalPair C densityFace w v : ℂ) := by
  unfold sumSides totalPair
  simp only [Int.cast_sum]
  refine sum_congr rfl ?_
  intro z hz
  exact sum_congr rfl fun i _ => pairD_vector hz ha hb i

theorem kinetic_exact (h : ExactColumns s) (k : ℕ) :
    (sumSides (chart s k) (rim s k) pairK (physical s k) (physical s k)).re =
      scale (chart s k) * blocks Columns.h k s.tree := by
  have hx : sumSides (chart s k) (rim s k) pairK (physical s k) (physical s k) =
      (allPairs (rows s) k (totalPair (chart s k) kineticFace) : ℂ) :=
    expand (bi_sides _ _ _ additiveK) _ fun _ hw _ hv =>
      sumK_vector (bridge_subset_edges hw) (bridge_subset_edges hv)
  rw [hx,Complex.intCast_re]
  exact aggregate (rows s) k (chart s k)
    (fun a b => (Local.blockColumns s.tree (b.minus a)).h)
    (totalPair (chart s k) kineticFace)
    (fun _ ha _ hb => join_h h (domain_fits _ ha) (domain_fits _ hb))

theorem density_exact (h : ExactColumns s) (k : ℕ) :
    (sumSides (chart s k) (rim s k) pairD (physical s k) (physical s k)).re =
      scale (chart s k) * blocks Columns.p k s.tree := by
  have hx : sumSides (chart s k) (rim s k) pairD (physical s k) (physical s k) =
      (allPairs (rows s) k (totalPair (chart s k) densityFace) : ℂ) :=
    expand (bi_sides _ _ _ additiveD) _ fun _ hw _ hv =>
      sumD_vector (bridge_subset_edges hw) (bridge_subset_edges hv)
  rw [hx,Complex.intCast_re]
  exact aggregate (rows s) k (chart s k)
    (fun a b => (Local.blockColumns s.tree (b.minus a)).p)
    (totalPair (chart s k) densityFace)
    (fun _ ha _ hb => join_p h (domain_fits _ ha) (domain_fits _ hb))

theorem energy_exact (h : ExactColumns s) (k : ℕ) (Δ : ℝ) :
    2 * unscaled (centres (chart s k)) (support (chart s k) (rim s k)) (physical s k) Δ =
      scale (chart s k) * (blocks Columns.h k s.tree + Δ * blocks Columns.p k s.tree) := by
  have sec := packet_sector (canonical h) k
  refine (physical_energy (C:=chart s k) (B:=rim s k) (domain_internal _ _) (physical s k) Δ sec).trans ?_
  rw [kinetic_exact h,density_exact h]
  ring

end Kagome.Endpoint.Tile
