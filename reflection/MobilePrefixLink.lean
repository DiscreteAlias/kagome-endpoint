import MobilePrefix
import Quick
import Kagome.Certificate.CanonicalBase
import Kagome.Certificate.CanonicalMobile00
import Kagome.Certificate.Checks.Mobile00

set_option maxRecDepth 200000
set_option maxHeartbeats 1000000000
set_option Elab.async false
namespace Kagome.Certificate.Fast

open Packed
private noncomputable def first512 : Tree := .leaf ⟨mobilePrefixWords, 0, 0⟩

private theorem prefix_eq : first512.rows = mobile00.rows.take 512 := by decide +kernel

private theorem prefix_valid :
    ∀ r ∈ Replay.decoded first512, Replay.Canonical Local.sparseTables.weights r := by
  intro r hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  rw [prefix_eq] at hw
  exact mobile00_checked.canonical mobile00_legal mobile00_shaped _
    (List.mem_map.mpr ⟨w,List.mem_of_mem_take hw,rfl⟩)

theorem mobileFirst512 :
    (Packed.mobile00.rows.take 512).flatMap codes =
      (decodeBlocks 192 256 mobilePrefixCodes).filter (· != 0) := by
  rw [← prefix_eq, Quick.source prefix_valid]
  exact mobilePrefixOk

#print axioms mobileFirst512
end Kagome.Certificate.Fast
