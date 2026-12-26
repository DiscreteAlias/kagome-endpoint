import Kagome.Certificate.CanonicalShape
import Kagome.Certificate.Data.Triangle

set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed

theorem triangle_shaped : triangle.shaped = true := by decide +kernel

theorem triangle_padding : ∀ w ∈ triangle.rows,
    ∀ i j, i ≤ j → j < 8 → label w i = 0 → label w j = 0 ∧ location w j = 0 :=
  fun w hw => shape_padding ((treeShape triangle).mp triangle_shaped w hw)

end Kagome.Certificate.Packed
