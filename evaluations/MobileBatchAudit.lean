import Quick
import Kagome.Certificate.CanonicalBase
import Kagome.Certificate.CanonicalMobile00
import Kagome.Certificate.Checks.Mobile00
import MobileSrc00Part0
import MobileSrc00Part1
import MobileSrc00Part2
import MobileSrc00Part3
import MobileGroupedPart0
import MobileKeyRow0
import MobileGridRow0

/-! Independent checks on modules used by the complete mobile proof.
The initial segment of the sorted destination need not correspond to the
initial segment of the unsorted source. The tests keep the two separate. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000
set_option Elab.async false
namespace Kagome.Certificate.Fast
open Packed

private noncomputable def first2048 : Tree := .leaf ⟨
  ((mobileEventsPart00_0Words ++ mobileEventsPart00_1Words) ++
    (mobileEventsPart00_2Words ++ mobileEventsPart00_3Words)), 0, 0⟩

private theorem mobile_prefix_eq : first2048.rows = mobile00.rows.take 2048 := by decide +kernel

private theorem mobile_prefix_valid :
    ∀ r ∈ Replay.decoded first2048, Replay.Canonical Local.sparseTables.weights r := by
  intro r hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  rw [mobile_prefix_eq] at hw
  exact mobile00_checked.canonical mobile00_legal mobile00_shaped _
    (List.mem_map.mpr ⟨w,List.mem_of_mem_take hw,rfl⟩)

theorem mobileFirst2048 :
    (Packed.mobile00.rows.take 2048).flatMap codes =
      (decodeBlocks 192 256 ((mobileEventsPart00_0Codes ++ mobileEventsPart00_1Codes) ++
        (mobileEventsPart00_2Codes ++ mobileEventsPart00_3Codes))).filter (· != 0) := by
  rw [← mobile_prefix_eq, Quick.source mobile_prefix_valid]
  exact (mobileEventsPart00_0Ok.join mobileEventsPart00_1Ok).join
    (mobileEventsPart00_2Ok.join mobileEventsPart00_3Ok)

#print axioms mobileFirst2048
#print axioms mobileKeyR0Ok
#print axioms mobileEventsRow0Ok
#print axioms mobileJoin13705
#print axioms Linear.Mixed.checkedSegment
end Kagome.Certificate.Fast
