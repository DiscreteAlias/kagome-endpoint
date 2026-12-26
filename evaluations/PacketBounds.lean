import Kagome.Certificate.PacketPairs
import Kagome.Certificate.ShiftData

/-! Thresholds for the literal sum over all ordered pairs of packet anchors.
The lemmas here are conditional on the five exact columns. They are applied
separately in each witness's evaluation module.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Evaluated
open Packet

private theorem below_cut {x a b : Int} (h : a ≤ x) (k : x ≤ b) :
    x*x ≤ b*x + a*x - a*b := by
  have e := Int.mul_nonneg (Int.sub_nonneg.mpr h) (Int.sub_nonneg.mpr k)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x b] at e
  omega

private theorem above_cut {x a : Int} (h : a ≤ x) :
    a*x + a*x - a*a ≤ x*x := by
  have e := Int.mul_nonneg (Int.sub_nonneg.mpr h) (Int.sub_nonneg.mpr h)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x a] at e
  omega

theorem triangle_poly_of_columns {t : Packed.Tree} (h : ExactColumns ⟨t, Shifts.triangle⟩)
    {n : Nat} (hn : 1 ≤ n) :
    fromPairs heisenberg n t = 383858923968 * n * n + 1949166770976 * n - 565893153792 := by
  have hb : ∀ e ∈ Shifts.triangle, e.1.x.natAbs ≤ 1 ∧ e.1.y.natAbs ≤ 1 := by decide +kernel
  have e : fromPairs heisenberg n t = translatedSum heisenberg n Shifts.triangle :=
    h.packet _ rfl n
  rw [e, packet_polynomial _ _ _ (fun u hu =>
        ⟨Nat.le_trans (hb u hu).1 hn, Nat.le_trans (hb u hu).2 hn⟩),
      show total heisenberg Shifts.triangle = 383858923968 by decide +kernel,
      show linear heisenberg Shifts.triangle = 1949166770976 by decide +kernel,
      show constant heisenberg Shifts.triangle = -565893153792 by decide +kernel]
  rfl

theorem triangle_threshold_of_columns {t : Packed.Tree} (h : ExactColumns ⟨t, Shifts.triangle⟩)
    {n : Nat} (hn : 1 ≤ n) :
    6 * fromPairs heisenberg n t < 2 * (1166637505392 : Int) * n * n ↔ 388 ≤ n := by
  rw [triangle_poly_of_columns h hn, Int.mul_assoc 383858923968, Int.mul_assoc (2 * 1166637505392)]
  by_cases k : 388 ≤ n
  · have b := above_cut (x:=(n:Int)) (a:=388) (by omega)
    omega
  · have b := below_cut (x:=(n:Int)) (a:=1) (b:=387) (by omega) (by omega)
    omega

theorem mobile_poly_of_columns {t : Packed.Tree} (h : ExactColumns ⟨t, Shifts.mobile⟩)
    {n : Nat} (hn : 3 ≤ n) :
    fromPairs heisenberg n t =
      11894698012079024 * n * n + 72571864321119408 * n - 22099609506818148 := by
  have hb : ∀ e ∈ Shifts.mobile, e.1.x.natAbs ≤ 3 ∧ e.1.y.natAbs ≤ 3 := by decide +kernel
  have e : fromPairs heisenberg n t = translatedSum heisenberg n Shifts.mobile :=
    h.packet _ rfl n
  rw [e, packet_polynomial _ _ _ (fun u hu =>
        ⟨Nat.le_trans (hb u hu).1 hn, Nat.le_trans (hb u hu).2 hn⟩),
      show total heisenberg Shifts.mobile = 11894698012079024 by decide +kernel,
      show linear heisenberg Shifts.mobile = 72571864321119408 by decide +kernel,
      show constant heisenberg Shifts.mobile = -22099609506818148 by decide +kernel]
  rfl

theorem mobile_threshold_of_columns {t : Packed.Tree} (h : ExactColumns ⟨t, Shifts.mobile⟩)
    {n : Nat} (hn : 3 ≤ n) :
    400 * fromPairs heisenberg n t < 51 * (2 * (46655963626839540 : Int) * n * n) ↔
    28208 ≤ n := by
  rw [mobile_poly_of_columns h hn, Int.mul_assoc 11894698012079024,
    Int.mul_assoc (2 * 46655963626839540)]
  by_cases k : 28208 ≤ n
  · have b := above_cut (x:=(n:Int)) (a:=28208) (by omega)
    omega
  · have b := below_cut (x:=(n:Int)) (a:=3) (b:=28207) (by omega) (by omega)
    omega

#print axioms triangle_threshold_of_columns
#print axioms mobile_threshold_of_columns
end Kagome.Certificate.Evaluated
