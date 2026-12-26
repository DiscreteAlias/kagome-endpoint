import Kagome.Certificate.RowFacts
import Kagome.Certificate.CanonicalMobileUnique

/-! Exact properties consumed by the physical proof. The direct executable
is checked separately as a regression test. -/
set_option autoImplicit false
namespace Kagome.Certificate.Evaluated

theorem mobile_rows : Replay.RowFacts Packed.mobile Local.sparseTables :=
  ⟨Local.makeTables_eq, Packed.mobile_canonical, Packed.mobile_unique⟩

#print axioms mobile_rows
end Kagome.Certificate.Evaluated
