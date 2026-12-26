import Kagome.Certificate.RowFacts
import Kagome.Certificate.CanonicalTriangleUnique

/-! Exact properties consumed by the physical proof. The direct executable
is checked separately as a regression test. -/
set_option autoImplicit false
namespace Kagome.Certificate.Evaluated

theorem triangle_rows : Replay.RowFacts Packed.triangle Local.sparseTables :=
  ⟨Local.makeTables_eq, Packed.triangle_canonical, Packed.triangle_unique⟩

#print axioms triangle_rows
end Kagome.Certificate.Evaluated
