import Kagome.Certificate.Readback
import Kagome.Certificate.Data.Triangle
import Kagome.Certificate.Data.Mobile
import Kagome.Certificate.ShiftData
import Kagome.Certificate.Overlap

/-!
These computations take the displacement tables as inputs. Contract.lean checks
the computation producing each table when run. This module does not assume,
or prove, equality with a matrix element in the physical spin space.
-/
set_option autoImplicit false
namespace Kagome.Certificate
open Packet

structure Sheet where
  tree : Packed.Tree
  entries : List (Pos × Columns)

def small : Sheet := ⟨Packed.triangle, Shifts.triangle⟩
def large : Sheet := ⟨Packed.mobile, Shifts.mobile⟩

def isotropic (c : Columns) := c.h + c.p
def Sheet.D (s : Sheet) := s.tree.D
def Sheet.H (s : Sheet) := total Columns.h s.entries
def Sheet.P (s : Sheet) := total Columns.p s.entries
def Sheet.twice (s : Sheet) (n : Nat) := translatedSum isotropic n s.entries

def Sheet.summary (s : Sheet) (k d : Nat) (h p : Int) : Prop :=
  (s.tree.rows.length = k ∧ (∀ w ∈ s.tree.rows, Packed.particles w = 9) ∧
    (s.tree.rows.map Packed.dTerm).sum = d) ∧
  s.D = d ∧ s.H = h ∧ s.P = p

theorem small_data : small.summary 10026 1166637505392 294879902976 88979020992 :=
  ⟨Packed.triangle_checked.readback, Packed.triangle_checked.norm,
   by decide +kernel, by decide +kernel⟩

theorem large_data : large.summary 600000 46655963626839540 9055099028791680 2839598983287344 :=
  ⟨Packed.mobile_checked.readback, Packed.mobile_checked.norm,
   by decide +kernel, by decide +kernel⟩

/-- Cross-multiplied quotients, with denominators proved positive. -/
def Sheet.claim (s : Sheet) (a b u v : Int) : Prop :=
  0 < s.D ∧ 0 < b ∧ 0 < v ∧ (s.H+s.P)*b = a*(2*s.D) ∧ a*v < u*b

theorem small_price : small.claim 444281162 2700549781 1 6 := by
  unfold Sheet.claim
  rw [small_data.2.1,small_data.2.2.1,small_data.2.2.2]
  decide +kernel

theorem large_price : large.claim 36264323207558 284487583090485 51 400 := by
  unfold Sheet.claim
  rw [large_data.2.1,large_data.2.2.1,large_data.2.2.2]
  decide +kernel

theorem small_square {n : Nat} (hn : 1 ≤ n) :
    small.twice n = 383858923968 * n * n + 1949166770976 * n - 565893153792 := by
  have h : ∀ e ∈ small.entries, e.1.x.natAbs ≤ 1 ∧ e.1.y.natAbs ≤ 1 := by decide +kernel
  unfold Sheet.twice
  rw [packet_polynomial _ _ _ (fun e a => ⟨Nat.le_trans (h e a).1 hn, Nat.le_trans (h e a).2 hn⟩)]
  rw [show total isotropic small.entries = 383858923968 by decide +kernel,
      show linear isotropic small.entries = 1949166770976 by decide +kernel,
      show constant isotropic small.entries = -565893153792 by decide +kernel]
  rfl

theorem large_square {n : Nat} (hn : 3 ≤ n) :
    large.twice n = 11894698012079024 * n * n + 72571864321119408 * n - 22099609506818148 := by
  have h : ∀ e ∈ large.entries, e.1.x.natAbs ≤ 3 ∧ e.1.y.natAbs ≤ 3 := by decide +kernel
  unfold Sheet.twice
  rw [packet_polynomial _ _ _ (fun e a => ⟨Nat.le_trans (h e a).1 hn, Nat.le_trans (h e a).2 hn⟩)]
  rw [show total isotropic large.entries = 11894698012079024 by decide +kernel,
      show linear isotropic large.entries = 72571864321119408 by decide +kernel,
      show constant isotropic large.entries = -22099609506818148 by decide +kernel]
  rfl

theorem packet_35 : 20 * large.twice 35 < 3 * (2 * (large.D : Int) * 35 * 35) := by
  rw [large_square (by decide : 3 ≤ 35),large_data.2.1]
  decide +kernel

theorem packet_100000 : 400 * large.twice 100000 < 51 * (2 * (large.D : Int) * 100000 * 100000) := by
  rw [large_square (by decide : 3 ≤ 100000),large_data.2.1]
  decide +kernel

theorem packet_crossing :
    51 * (2 * (large.D : Int) * 28207 * 28207) ≤ 400 * large.twice 28207 ∧
    400 * large.twice 28208 < 51 * (2 * (large.D : Int) * 28208 * 28208) := by
  rw [large_square (by decide : 3 ≤ 28207),large_square (by decide : 3 ≤ 28208),large_data.2.1]
  decide +kernel

end Kagome.Certificate

