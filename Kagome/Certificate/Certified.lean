import Kagome.Certificate.Semantics
import Kagome.Certificate.Checks.Triangle
import Kagome.Certificate.Checks.Mobile
import Kagome.Certificate.Gram
import Kagome.Certificate.Moment
import Kagome.Certificate.Ledger

/-! Entry points for the two fully kernel-reduced witness invariants. -/
namespace Kagome.Certificate.Packed

def ValidRows (t : Tree) (n : Nat) (d : Int) : Prop :=
  t.rows.length = n ∧
    (∀ w ∈ t.rows, (∀ j ∈ labels w, j ≤ 66) ∧ (changed w).length ≤ 5 ∧ excess w = 1) ∧
    (t.rows.map normTerm).sum = d

theorem triangle_valid : ValidRows triangle 10026 1166637505392 :=
  triangle_checked.semantics triangle_legal

theorem mobile_valid : ValidRows mobile 600000 46655963626839540 :=
  mobile_checked.semantics mobile_legal

end Kagome.Certificate.Packed
