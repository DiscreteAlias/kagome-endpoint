import Kagome.Certificate.FastAssembly
import Kagome.Certificate.ColumnProof
import Kagome.Certificate.ExteriorConverse
import Kagome.Certificate.CheckMobileTable
import Kagome.Certificate.DensityGram
import Kagome.Certificate.Diagonal.Mobile
import evaluations.RowsMobile

/-! Separate the arithmetic at each displacement from the long input
permutation and grouped reduction. Neither expensive premise is an axiom. -/
set_option autoImplicit false
namespace Kagome.Certificate.Evaluated
open Packed Fast

private theorem mobile_diag_columns :
    (mobile.rows.map bridgeTerm).sum = 85947031958190840 ∧
    (mobile.rows.map ringTerm).sum = 620090189286348 :=
  mobile_checked.columns mobile_legal (by decide +kernel) (by decide +kernel) mobile_diag

theorem mobile_from_segments (matrices : Channels) {xs : List Nat}
    (perm : (Packed.mobile.rows.flatMap codes).Perm xs)
    (result : GoodSum (xs.length * xs.length) mobileExpected (pairTotal contrib xs xs)) :
    Exterior.Formula Packed.mobile Shifts.mobile ∧
    Exterior.check Packed.mobile Shifts.mobile = true ∧
    ExactColumns ⟨Packed.mobile,Shifts.mobile⟩ := by
  have direct := assemble matrices Packed.mobile_checked (by decide) mobile_rows perm result mobile_digits
  have diag : (Sheet.mk Packed.mobile Shifts.mobile).diagonalAgreement := by
    unfold Sheet.diagonalAgreement
    dsimp only
    rw [mobile_diag_columns.1,mobile_diag_columns.2]
    decide +kernel
  exact ⟨direct, direct.check_true Exterior.mobile_support.1,
    close_of_formula diag Exterior.mobile_support mobile_rows direct⟩

#print axioms mobile_from_segments
end Kagome.Certificate.Evaluated
