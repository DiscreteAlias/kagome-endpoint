import Kagome.Certificate.ColumnProof
import Kagome.Certificate.LocalElements

/-! Application of the local theorems to any closed certificate. This
file contains no witness evaluation. Closure is an explicit hypothesis. -/

set_option autoImplicit false
namespace Kagome.Certificate.Local

/-- Three columns use the three-site matrix sums. The two diagonal columns
are the packed sums, whose local operators appear in bridge_diagonal
and density_blocks. -/
def blockColumns (t : Packed.Tree) (z : Pos) : Columns where
  ringKinetic := blockKinetic (Replay.decoded t) z
  bridgeDiagonal := if z = Pos.origin then ((t.rows.map Packed.bridgeTerm).sum : Int) else 0
  radialHopping := blockHopping (Replay.decoded t) z
  ringDensity := if z = Pos.origin then ((t.rows.map Packed.ringTerm).sum : Int) else 0
  radialDensity := blockDensity (Replay.decoded t) z

theorem blockColumns_eq (t : Packed.Tree) (z : Pos) :
    blockColumns t z = Exterior.direct t z := by
  obtain ⟨k,h,p⟩ := exterior_blocks (Replay.decoded t) z
  rw [blockColumns, Exterior.direct, k, h, p]

/-- All displacements are covered, including displacements omitted from
the table. The equality here is with a sum over pairs of focused words. -/
theorem closed_blocks {s : Sheet} (h : ExactColumns s) (z : Pos) :
    blockColumns s.tree z = Exterior.entryAt s.entries z :=
  (blockColumns_eq s.tree z).trans (h.values z)

theorem closed_table {s : Sheet} (h : ExactColumns s) :
    ((Exterior.support s.entries).map (fun z => (z, blockColumns s.tree z))) = s.entries := by
  simp only [blockColumns_eq]
  exact h.recover

theorem closed_scale {s : Sheet} (h : ExactColumns s) {x : Exterior.Focus}
    (hx : x ∈ Exterior.rings (Replay.decoded s.tree) ∨
      ∃ i : Fin 6, x ∈ Exterior.ends i (Replay.decoded s.tree)) :
    ∃ u ∈ Replay.decoded s.tree, x.coeff = u.coeff ∧
      0 < weight x.ring ∧ u.mass % weight x.ring = 0 ∧
      u.mass / weight x.ring = Exterior.factor x.outside := by
  have r := h.table
  have scale := focus_scale r.matrices r.valid hx
  rw [weights_eq r.matrices x.ring x.ring.isLt] at scale
  exact scale

theorem closed_normalization {s : Sheet} (h : ExactColumns s) {x : Exterior.Focus}
    (hx : x ∈ Exterior.rings (Replay.decoded s.tree) ∨
      ∃ i : Fin 6, x ∈ Exterior.ends i (Replay.decoded s.tree))
    (q : Nat) (hq : 6 ≤ q) (z : Pos) (y : Exterior.Focus) (a : Int) :
    6 ^ q * aligned z x y a =
      if y.anchor.plus z = x.anchor ∧ y.outside = x.outside then
        6 ^ 6 * (fullGram q x.outside * x.coeff * y.coeff * a)
      else 0 := by
  have r := h.table
  have b := focus_count (t:=sparseTables) r.valid hx
  exact aligned_normalization (t:=sparseTables) r.valid hx q (by omega) z y a

end Kagome.Certificate.Local
