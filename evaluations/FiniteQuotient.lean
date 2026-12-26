import evaluations.PacketBounds
import Kagome.Certificate.LocalExterior

/-! The exact quotient of the recovered integer sums. This file is independent
of any particular input tree. The finite arithmetic has no spin-space claims. -/
set_option autoImplicit false
namespace Kagome.Certificate.Evaluated
open Packet

def FiniteQuotient (t : Packed.Tree) (ds : Exterior.Table)
    (k d : Nat) (a b u v : Int) : Prop :=
  t.rows.length = k ∧ (∀ w ∈ t.rows, Packed.particles w = 9) ∧
  (t.rows.map Packed.dTerm).sum = d ∧ 0 < d ∧ 0 < b ∧ 0 < v ∧
  total heisenberg (evaluated t (Exterior.support ds)) * b = a * (2 * (d : Int)) ∧
  a * v < u * b ∧
  (∀ z, z ∉ Exterior.support ds → Exterior.direct t z = {}) ∧
  (∀ z, Local.blockKinetic (Replay.decoded t) z =
          Exterior.expected ds Columns.ringKinetic z ∧
        Local.blockHopping (Replay.decoded t) z =
          Exterior.expected ds Columns.radialHopping z ∧
        Local.blockDensity (Replay.decoded t) z =
          Exterior.expected ds Columns.radialDensity z)

theorem finite_quotient_of_columns {t : Packed.Tree} {ds : Exterior.Table}
    {k d : Nat} {a b u v : Int}
    (checked : Packed.Verified t k d) (cols : ExactColumns ⟨t,ds⟩)
    (formula : Exterior.Formula t ds)
    (arith : 0 < d ∧ 0 < b ∧ 0 < v ∧ total heisenberg ds * b = a * (2 * (d : Int)) ∧
      a * v < u * b) : FiniteQuotient t ds k d a b u v := by
  obtain ⟨len,charge,norm⟩ := checked.readback
  obtain ⟨hd,hb,hv,e,price⟩ := arith
  have got : evaluated t (Exterior.support ds) = ds := cols.recover
  exact ⟨len,charge,norm,hd,hb,hv,by rw [got]; exact e,price, cols.outside,
    Local.exterior_formula formula⟩

theorem triangle_exact_fraction {t : Packed.Tree}
    (checked : Packed.Verified t 10026 1166637505392)
    (cols : ExactColumns ⟨t,Shifts.triangle⟩)
    (formula : Exterior.Formula t Shifts.triangle) :
    FiniteQuotient t Shifts.triangle 10026 1166637505392 444281162 2700549781 1 6 :=
  finite_quotient_of_columns checked cols formula (by decide +kernel)

theorem mobile_exact_fraction {t : Packed.Tree}
    (checked : Packed.Verified t 600000 46655963626839540)
    (cols : ExactColumns ⟨t,Shifts.mobile⟩)
    (formula : Exterior.Formula t Shifts.mobile) :
    FiniteQuotient t Shifts.mobile 600000 46655963626839540 36264323207558 284487583090485 51 400 :=
  finite_quotient_of_columns checked cols formula (by decide +kernel)

#print axioms triangle_exact_fraction
#print axioms mobile_exact_fraction
end Kagome.Certificate.Evaluated
