import Kagome.Endpoint.TileDiag
import Kagome.Endpoint.TileSum

/-! The five columns give exactly two coefficients of the single-face
bilinear form for every ordered pair of packet anchors. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Tile
open Finset Certificate


variable {s : Sheet} {a b : Pos} {C : Finset Pos}

def kineticFace (w v : List Token) (z : Pos) (i : Fin 6) : ℤ :=
  ringK w v z i + bridgeD w v z i + radialH w v z i

def densityFace (w v : List Token) (z : Pos) (i : Fin 6) : ℤ :=
  ringP w v z i + radialD w v z i

theorem join_h (h : Closed s)
    (ha : Fits C (Replay.decoded s.tree) a) (hb : Fits C (Replay.decoded s.tree) b) :
    (6:ℤ)^C.card * (Local.blockColumns s.tree (b.minus a)).h =
      6^6 * rowPairs (Replay.decoded s.tree) a b (totalPair C kineticFace) := by
  obtain ⟨_,p⟩ := h.table
  change 6^C.card * (Local.blockKinetic (Replay.decoded s.tree) (b.minus a) +
      (Local.blockColumns s.tree (b.minus a)).bridgeDiagonal +
      Local.blockHopping (Replay.decoded s.tree) (b.minus a)) = _
  rw [mul_add,mul_add,kinetic_sum p.valid ha hb,bridgeD_sum h ha hb,
      hopping_sum p.valid ha hb,← mul_add,← mul_add,RowSum.plus_pairs,RowSum.plus_pairs]
  apply congrArg (fun p => (6:ℤ)^6 * rowPairs (Replay.decoded s.tree) a b p)
  funext w v
  simp only [totalPair,kineticFace,mul_add,sum_add_distrib]

theorem join_p (h : Closed s)
    (ha : Fits C (Replay.decoded s.tree) a) (hb : Fits C (Replay.decoded s.tree) b) :
    (6:ℤ)^C.card * (Local.blockColumns s.tree (b.minus a)).p =
      6^6 * rowPairs (Replay.decoded s.tree) a b (totalPair C densityFace) := by
  obtain ⟨_,p⟩ := h.table
  change 6^C.card * ((Local.blockColumns s.tree (b.minus a)).ringDensity +
      Local.blockDensity (Replay.decoded s.tree) (b.minus a)) = _
  rw [mul_add,ringP_sum h ha hb,density_sum p.valid ha hb,← mul_add,RowSum.plus_pairs]
  apply congrArg (fun p => (6:ℤ)^6 * rowPairs (Replay.decoded s.tree) a b p)
  funext w v
  simp only [totalPair,densityFace,mul_add,sum_add_distrib]

end Kagome.Endpoint.Tile
