import Kagome.Endpoint.TileBilinearBlocks
import Kagome.Endpoint.TilePacket

/-! Equality of each physical matrix element with an uncontracted local
ring/bridge expression on two translated certificate words. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
noncomputable section
namespace Kagome.Endpoint.Tile
open Spin Finset Variational Certificate
open Plateau (Spins)
open RingGeometry
open scoped Classical ComplexConjugate

variable {C : Finset Pos} {B : Finset BondKey} {z : Pos} {w v : List Token}

theorem spectators_gram (C : Finset Pos) (z : Pos) (w v : List Token) :
    spectators C z (modes w) (modes v) = restGram C w v z := by
  simp only [spectators,modes,dot_basis,restGram]



theorem pairK_vector (hz : z ∈ C) (ha : bridges w ⊆ B) (hd : bridges v ⊆ B)
    (i : Fin 6) :
    pairK (support C B) (vector C w) (vector C v) (ring z i) (ring z (next i)) (edge z i) =
      ((restGram C w v z * (ringK w v z i + bridgeD w v z i + radialH w v z i) : ℤ) : ℂ) := by
  rw [vector,vector,show edge z i = pin (key z i) from rfl,pairK_wave hz ha hd,spectators_gram]
  simp only [modes,← triangle_kinetic,ringK,bridgeD,radialH,
    both_iff (bridges w) (bridges v) (key z i),
    del_iff (bridges w) (bridges v) (key z i),
    del_right (bridges w) (bridges v) (key z i)]
  by_cases a : key z i ∈ bridges w <;> by_cases d : key z i ∈ bridges v <;>
    by_cases e : (bridges w).erase (key z i) = (bridges v).erase (key z i) <;>
    simp only [a,d,e] <;> simp [(Local.triangle_occupied i (label w z) (label v z)).1,
      (Local.triangle_empty i (label w z) (label v z)).1]

theorem pairD_vector (hz : z ∈ C) (ha : bridges w ⊆ B) (hd : bridges v ⊆ B)
    (i : Fin 6) :
    pairD (support C B) (vector C w) (vector C v) (ring z i) (ring z (next i)) (edge z i) =
      ((restGram C w v z * (ringP w v z i + radialD w v z i) : ℤ) : ℂ) := by
  rw [vector,vector,show edge z i = pin (key z i) from rfl,pairD_wave hz ha hd,spectators_gram]
  simp only [modes,← triangle_density,ringP,radialD,
    both_iff (bridges w) (bridges v) (key z i)]
  by_cases a : key z i ∈ bridges w <;> by_cases d : key z i ∈ bridges v <;>
    by_cases e : (bridges w).erase (key z i) = (bridges v).erase (key z i) <;>
    simp only [a,d,e] <;> simp [(Local.triangle_create i (label w z) (label v z)).2,
      (Local.triangle_remove i (label w z) (label v z)).2]

end Kagome.Endpoint.Tile

