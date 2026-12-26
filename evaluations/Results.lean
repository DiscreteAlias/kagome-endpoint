import Kagome.Certificate.PacketPairs
import Kagome.Certificate.LocalElements
import evaluations.RowsTriangle
import evaluations.RowsMobile
import evaluations.PairsTriangle
import evaluations.PairsMobile

/-!
Assemble both evaluations and specialize the packet theorem.
The four finite computations are the sole uses of native_decide.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Evaluated
open Packet

theorem triangle_closed : Closed small :=
  close small_agreement Exterior.triangle_support triangle_direct triangle_exteriors

theorem mobile_closed : Closed large :=
  close large_agreement Exterior.mobile_support mobile_direct mobile_exteriors

/-- At every displacement, the three remaining columns are the literal
sums of local triangle blocks, with both orientations of every hop. -/
def Blocks (t : Packed.Tree) (ds : Exterior.Table) : Prop :=
  ∀ z, Local.blockKinetic (Replay.decoded t) z = Exterior.expected ds Columns.ringKinetic z ∧
    Local.blockHopping (Replay.decoded t) z = Exterior.expected ds Columns.radialHopping z ∧
    Local.blockDensity (Replay.decoded t) z = Exterior.expected ds Columns.radialDensity z

theorem triangle_blocks : Blocks Packed.triangle Shifts.triangle :=
  Local.exterior_formula (Exterior.sound triangle_exteriors)

theorem mobile_blocks : Blocks Packed.mobile Shifts.mobile :=
  Local.exterior_formula (Exterior.sound mobile_exteriors)

theorem triangle_pair_polynomial {n : Nat} (hn : 1 ≤ n) :
    fromPairs isotropic n Packed.triangle =
      383858923968 * n * n + 1949166770976 * n - 565893153792 :=
  (triangle_closed.packet isotropic rfl n).trans (small_square hn)

theorem mobile_pair_polynomial {n : Nat} (hn : 3 ≤ n) :
    fromPairs isotropic n Packed.mobile =
      11894698012079024 * n * n + 72571864321119408 * n - 22099609506818148 :=
  (mobile_closed.packet isotropic rfl n).trans (large_square hn)

theorem mobile_pair_crossing :
    51 * (2 * (large.D : Int) * 28207 * 28207) ≤
      400 * fromPairs isotropic 28207 Packed.mobile ∧
    400 * fromPairs isotropic 28208 Packed.mobile <
      51 * (2 * (large.D : Int) * 28208 * 28208) := by
  change _ ≤ 400 * fromPairs isotropic 28207 large.tree ∧
    400 * fromPairs isotropic 28208 large.tree < _
  rw [mobile_closed.packet isotropic rfl,mobile_closed.packet isotropic rfl]
  exact packet_crossing

/-- Sums over the complete support, evaluated on the packed records. -/
def three (t : Packed.Tree) (zs : List Pos) : Int × Int × Int :=
  let ds := evaluated t zs
  (total Columns.ringKinetic ds, total Columns.radialHopping ds, total Columns.radialDensity ds)

private theorem recover_three {s : Sheet} (h : Closed s) :
    three s.tree (Exterior.support s.entries) =
      (total Columns.ringKinetic s.entries, total Columns.radialHopping s.entries,
       total Columns.radialDensity s.entries) := by
  unfold three
  rw [h.recover]

theorem triangle_three :
    three Packed.triangle (Exterior.support Shifts.triangle) =
      (2099519021088, -3617777782656, 73470475008) :=
  (recover_three triangle_closed).trans (by decide +kernel)

theorem mobile_three :
    three Packed.mobile (Exterior.support Shifts.mobile) =
      (94984610625276696, -171876543554675856, 2219508794000996) :=
  (recover_three mobile_closed).trans (by decide +kernel)

#print axioms triangle_three
#print axioms mobile_three
#print axioms triangle_closed
#print axioms mobile_closed
#print axioms triangle_blocks
#print axioms mobile_blocks
#print axioms triangle_pair_polynomial
#print axioms mobile_pair_polynomial
#print axioms mobile_pair_crossing
end Kagome.Certificate.Evaluated
