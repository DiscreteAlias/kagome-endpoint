import Kagome.Certificate.Certified
import Kagome.Certificate.DensityGram
import Kagome.Certificate.Diagonal.Triangle
import Kagome.Certificate.Diagonal.Mobile

/-! Two columns of the displacement tables are derived directly from every
row. Their only possible displacement is zero for the canonical words. -/
namespace Kagome.Certificate
open Packed Packet

theorem triangle_columns :
    (triangle.rows.map bridgeTerm).sum = 1813138664544 ∧
    (triangle.rows.map ringTerm).sum = 15508545984 :=
  triangle_checked.columns triangle_legal (by decide +kernel) (by decide +kernel) triangle_diag

theorem mobile_columns :
    (mobile.rows.map bridgeTerm).sum = 85947031958190840 ∧
    (mobile.rows.map ringTerm).sum = 620090189286348 :=
  mobile_checked.columns mobile_legal (by decide +kernel) (by decide +kernel) mobile_diag

def Sheet.diagonalAgreement (s : Sheet) : Prop :=
    ((s.tree.rows.map bridgeTerm).sum : Int) = total Columns.bridgeDiagonal s.entries ∧
    ((s.tree.rows.map ringTerm).sum : Int) = total Columns.ringDensity s.entries ∧
    (∀ e ∈ s.entries, e.1 ≠ Pos.origin → e.2.bridgeDiagonal = 0 ∧ e.2.ringDensity = 0)

theorem small_agreement : small.diagonalAgreement := by
  unfold Sheet.diagonalAgreement small
  dsimp only
  rw [triangle_columns.1,triangle_columns.2]
  decide +kernel

theorem large_agreement : large.diagonalAgreement := by
  unfold Sheet.diagonalAgreement large
  dsimp only
  rw [mobile_columns.1,mobile_columns.2]
  decide +kernel

end Kagome.Certificate
