import Kagome.Endpoint.TileMasks
/-! Finite physical product waves and their exact Gram factorization. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
noncomputable section
namespace Kagome.Endpoint.Tile
open Spin Finset Variational Certificate
open Plateau (Spins)
open RingGeometry
open scoped Classical ComplexConjugate

def wave (C : Finset Pos) (A : Finset BondKey) (F : Pos → Mode) : PatchState :=
  fun t => if Valid C A t then ((∏ z ∈ C, F z (read t z) : ℤ) : ℂ) else 0

variable {C : Finset Pos} {A D B : Finset BondKey} {t : Conf} {F : Pos → Mode}
theorem wave_valid (h : wave C A F t ≠ 0) : Valid C A t := by
  by_contra he
  exact h (if_neg he)

theorem wave_on (C : Finset Pos) (ha : A ⊆ B) (F : Pos → Mode) :
    On (support C B) (wave C A F) := by
  intro t h
  rw [← (wave_valid h).recover]
  exact in_config _ ha

theorem wave_at (x : Pattern C) (A : Finset BondKey) (F : Pos → Mode) :
    wave C A F (config C A x) = ((∏ z : C, F z (x z) : ℤ) : ℂ) := by
  rw [wave,if_pos (valid_config x),← prod_attach,attach_eq_univ]
  simp only [config_read]

theorem wave_sector (C : Finset Pos) (A : Finset BondKey) (J : Pos → ℕ) :
    Sector ((∑ z ∈ C, flips (J z)) + A.card) (wave C A (fun z => basisMode (J z))) := by
  intro t h
  by_contra nz
  let x : Pattern C := fun z => read t z
  have eq : config C A x = t := (wave_valid nz).recover
  rw [← eq,wave_at] at nz
  have ok (i : C) : pop6 (x i) = flips (J i) := by
    apply basis_occupation
    intro bad
    exact nz (by rw [prod_eq_zero (mem_univ i) (show basisMode (J i) (x i) = 0 from bad),
      Int.cast_zero])
  apply h
  rw [← eq,config_card,sum_congr rfl (fun z _ => ok z)]
  rw [← C.sum_attach (fun z => flips (J z)),attach_eq_univ]

theorem pairing (ha : A ⊆ B) (_hd : D ⊆ B) (F G : Pos → Mode) :
    localBra (support C B) (wave C A F) (wave C D G) =
    ((if A = D then ∏ z ∈ C, dot (F z) (G z) else 0 : ℤ) : ℂ) := by
  by_cases same : A = D
  · subst D
    rw [if_pos rfl,localBra]
    have sub : univ.image (config C A) ⊆ (support C B).powerset := by
      intro t ht
      obtain ⟨x,_,rfl⟩ := mem_image.mp ht
      exact mem_powerset.mpr (in_config x ha)
    rw [← sum_subset sub, sum_image (config_inj C A).injOn]
    · have eq : (∏ z ∈ C, dot (F z) (G z)) =
          ∑ x : Pattern C, ∏ z : C, F z (x z) * G z (x z) := by
        rw [← prod_attach,attach_eq_univ]
        exact Fintype.prod_sum (fun (z : C) (m : Fin 64) => F z m * G z m)
      rw [eq,Int.cast_sum]
      apply sum_congr rfl
      intro x _
      rw [wave_at,wave_at,prod_mul_distrib]
      simp
    · intro t _ hout
      have zero : wave C A F t = 0 := by
        by_contra nz
        exact hout (mem_image.mpr ⟨_,mem_univ _,(wave_valid nz).recover⟩)
      simp [zero]
  · rw [if_neg same,Int.cast_zero,localBra]
    apply sum_eq_zero
    intro t _
    by_cases h : wave C A F t = 0
    · simp [h]
    have zero : wave C D G t = 0 := by
      by_contra h'
      exact same (Finset.ext fun b => ((wave_valid h).pin_mem b).symm.trans
        ((wave_valid h').pin_mem b))
    simp [zero]

end Kagome.Endpoint.Tile
