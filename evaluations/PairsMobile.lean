import evaluations.FiniteQuotient
import Kagome.Certificate.FastChannels
import evaluations.FinishMobile
import MobileEvents
import MobileGrouped

set_option autoImplicit false
namespace Kagome.Certificate.Evaluated
open Fast

theorem mobile_result :
    Exterior.Formula Packed.mobile Shifts.mobile ∧
    Exterior.check Packed.mobile Shifts.mobile = true ∧
    ExactColumns ⟨Packed.mobile,Shifts.mobile⟩ := by
  have result := mobile_grouped
  rw [show mobileTotal = mobileExpected by decide +kernel] at result
  exact mobile_from_segments channels mobileEventsSorted result

theorem mobile_formula : Exterior.Formula Packed.mobile Shifts.mobile :=
  mobile_result.1

theorem mobile_exteriors : Exterior.check Packed.mobile Shifts.mobile = true :=
  mobile_result.2.1

theorem mobile_exact : ExactColumns ⟨Packed.mobile, Shifts.mobile⟩ :=
  mobile_result.2.2

theorem mobile_packet_iff {n : Nat} (hn : 3 ≤ n) :
    400 * fromPairs Packet.heisenberg n Packed.mobile < 51 * (2 * (46655963626839540 : Int) * n * n) ↔
      28208 ≤ n :=
  mobile_threshold_of_columns mobile_exact hn

theorem mobile_quotient :
    FiniteQuotient Packed.mobile Shifts.mobile
      600000 46655963626839540 36264323207558 284487583090485 51 400 :=
  mobile_exact_fraction Packed.mobile_checked mobile_exact mobile_formula

#print axioms mobile_quotient
#print axioms mobile_result
#print axioms mobile_exact
#print axioms mobile_packet_iff
#print axioms mobile_formula
#print axioms mobile_exteriors
end Kagome.Certificate.Evaluated
