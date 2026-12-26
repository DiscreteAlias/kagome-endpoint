import Kagome.Certificate.FastAssembly
import Kagome.Certificate.ColumnProof
import Kagome.Certificate.ExteriorConverse
import Kagome.Certificate.CheckTriangleTable
import Kagome.Certificate.DensityGram
import Kagome.Certificate.Diagonal.Triangle
import evaluations.RowsTriangle

/-! Separate the arithmetic at each displacement from the long input
permutation and grouped reduction. Neither expensive premise is an axiom. -/
set_option autoImplicit false
namespace Kagome.Certificate.Evaluated
open Packed Fast

private theorem triangle_diag_columns :
    (triangle.rows.map bridgeTerm).sum = 1813138664544 ∧
    (triangle.rows.map ringTerm).sum = 15508545984 :=
  triangle_checked.columns triangle_legal (by decide +kernel) (by decide +kernel) triangle_diag

theorem triangle_from_segments (matrices : Channels) {xs : List Nat}
    (perm : (Packed.triangle.rows.flatMap codes).Perm xs)
    (result : GoodSum (xs.length * xs.length) triangleExpected (pairTotal contrib xs xs)) :
    Exterior.Formula Packed.triangle Shifts.triangle ∧
    Exterior.check Packed.triangle Shifts.triangle = true ∧
    ExactColumns ⟨Packed.triangle,Shifts.triangle⟩ := by
  have direct := assemble matrices Packed.triangle_checked (by decide) triangle_rows perm result triangle_digits
  have diag : (Sheet.mk Packed.triangle Shifts.triangle).diagonalAgreement := by
    unfold Sheet.diagonalAgreement
    dsimp only
    rw [triangle_diag_columns.1,triangle_diag_columns.2]
    decide +kernel
  exact ⟨direct, direct.check_true Exterior.triangle_support.1,
    close_of_formula diag Exterior.triangle_support triangle_rows direct⟩

#print axioms triangle_from_segments
end Kagome.Certificate.Evaluated
