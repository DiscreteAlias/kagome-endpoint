import Kagome.Certificate.Readback
import Kagome.Certificate.Overlap
import Kagome.Certificate.DiagonalSpec
import Kagome.Certificate.ShiftData

/-! The abstract sheet interface is independent of both coefficient vectors. -/
set_option autoImplicit false
namespace Kagome.Certificate
open Packed Packet

structure Sheet where
  tree : Packed.Tree
  entries : List (Pos × Columns)

def Sheet.diagonalAgreement (s : Sheet) : Prop :=
    ((s.tree.rows.map bridgeTerm).sum : Int) = total Columns.bridgeDiagonal s.entries ∧
    ((s.tree.rows.map ringTerm).sum : Int) = total Columns.ringDensity s.entries ∧
    (∀ e ∈ s.entries, e.1 ≠ Pos.origin → e.2.bridgeDiagonal = 0 ∧ e.2.ringDensity = 0)

end Kagome.Certificate
