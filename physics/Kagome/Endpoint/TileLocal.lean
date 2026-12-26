import Kagome.Endpoint.FromRows

/-! Local six-spin modes, their one-site operations and the integer pairing. -/
set_option autoImplicit false
noncomputable section
namespace Kagome.Endpoint.Tile
open Certificate

abbrev Mode := Fin 64 → ℤ

def dot (f g : Mode) : ℤ := ∑ m, f m * g m
def basisMode (j : ℕ) : Mode := fun m => basis j m.val
def lower (s : Fin 6) (f : Mode) : Mode := fun m =>
  if Local.occupied m s then 0 else f ⟨Local.inserted m s % 64, by omega⟩
def count (s : Fin 6) (f : Mode) : Mode := fun m => if Local.occupied m s then f m else 0

theorem sum64 (f : ℕ → ℤ) :
    ∑ m : Fin 64, f m.val = ((List.range 64).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem dot_basis (j k : ℕ) : dot (basisMode j) (basisMode k) = gram j k := by
  rw [Local.gram_sum]
  exact sum64 (fun m => basis j m * basis k m)

end Kagome.Endpoint.Tile
