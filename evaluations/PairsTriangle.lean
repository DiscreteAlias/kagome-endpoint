import evaluations.FiniteQuotient
import Kagome.Certificate.FastChannels
import evaluations.FinishTriangle
import TriangleEvents
import TriangleGrouped

set_option autoImplicit false
namespace Kagome.Certificate.Evaluated
open Fast

theorem triangle_result :
    Exterior.Formula Packed.triangle Shifts.triangle ∧
    Exterior.check Packed.triangle Shifts.triangle = true ∧
    ExactColumns ⟨Packed.triangle,Shifts.triangle⟩ := by
  have result := triangle_grouped
  rw [show triangleTotal = triangleExpected by decide +kernel] at result
  exact triangle_from_segments channels triangleEventsSorted result

theorem triangle_formula : Exterior.Formula Packed.triangle Shifts.triangle :=
  triangle_result.1

theorem triangle_exteriors : Exterior.check Packed.triangle Shifts.triangle = true :=
  triangle_result.2.1

theorem triangle_exact : ExactColumns ⟨Packed.triangle, Shifts.triangle⟩ :=
  triangle_result.2.2

theorem triangle_packet_iff {n : Nat} (hn : 1 ≤ n) :
    6 * fromPairs Packet.heisenberg n Packed.triangle < 2 * (1166637505392 : Int) * n * n ↔
      388 ≤ n :=
  triangle_threshold_of_columns triangle_exact hn

theorem triangle_quotient :
    FiniteQuotient Packed.triangle Shifts.triangle
      10026 1166637505392 444281162 2700549781 1 6 :=
  triangle_exact_fraction Packed.triangle_checked triangle_exact triangle_formula

#print axioms triangle_quotient
#print axioms triangle_result
#print axioms triangle_exact
#print axioms triangle_packet_iff
#print axioms triangle_formula
#print axioms triangle_exteriors
end Kagome.Certificate.Evaluated
