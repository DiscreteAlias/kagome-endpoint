import Kagome.Endpoint.TileBilinear

/-! The local occupation matrix multiplies the product of the spectator
inner products. Only the active bridge may change between the two words. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
noncomputable section
namespace Kagome.Endpoint.Tile
open Spin Finset Variational Certificate
open Plateau (Spins)
open RingGeometry
open scoped Classical ComplexConjugate

variable {C : Finset Pos} {A D B : Finset BondKey} {z : Pos}

theorem del_iff (A D : Finset BondKey) (b : BondKey) :
    A.erase b = D ↔ b ∉ D ∧ A.erase b = D.erase b := by
  constructor
  · rintro rfl
    exact ⟨notMem_erase b A,erase_idem.symm⟩
  · rintro ⟨no,eq⟩
    rwa [erase_eq_of_notMem no] at eq

theorem del_right (A D : Finset BondKey) (b : BondKey) :
    A = D.erase b ↔ b ∉ A ∧ A.erase b = D.erase b := by
  rw [eq_comm,del_iff,(show D.erase b = A.erase b ↔ A.erase b = D.erase b from eq_comm)]

theorem both_iff (A D : Finset BondKey) (b : BondKey) :
    A = D ↔ (b ∈ A ↔ b ∈ D) ∧ A.erase b = D.erase b := by
  constructor
  · rintro rfl
    simp
  rintro ⟨e,q⟩
  by_cases h : b ∈ A
  · rw [← insert_erase h,← insert_erase (e.mp h),q]
  · rwa [erase_eq_of_notMem h,erase_eq_of_notMem (mt e.mpr h)] at q


theorem pairK_wave (hz : z ∈ C) (ha : A ⊆ B) (hd : D ⊆ B)
    (F G : Pos → Mode) (i : Fin 6) (b : BondKey) :
    pairK (support C B) (wave C A F) (wave C D G) (ring z i) (ring z (next i)) (pin b) =
      ((if A.erase b = D.erase b then spectators C z F G *
        kineticBlock i (F z) (G z) (decide (b ∈ A)) (decide (b ∈ D)) else 0 : ℤ) : ℂ) := by
  have ae : A.erase b ⊆ B := (erase_subset b A).trans ha
  have de : D.erase b ⊆ B := (erase_subset b D).trans hd
  simp only [pairK,number_ring hz,raise_ring hz,raise_pin,number_pin,kineticBlock]
  by_cases a : b ∈ A <;> by_cases d : b ∈ D <;> by_cases e : A.erase b = D.erase b
  all_goals
    simp only [a,d,↓reduceIte,decide_true,decide_false,bra_zero_left,bra_zero_right,
      bra_split hz ha hd,bra_split hz ae hd,bra_split hz ha de,
      spectators_left,spectators_right,change_self]
    simp only [both_iff A D b,del_iff A D b,del_right A D b,a,d,e]
    simp <;> try simp only [d,↓reduceIte]
    all_goals ring


theorem pairD_wave (hz : z ∈ C) (ha : A ⊆ B) (hd : D ⊆ B)
    (F G : Pos → Mode) (i : Fin 6) (b : BondKey) :
    pairD (support C B) (wave C A F) (wave C D G) (ring z i) (ring z (next i)) (pin b) =
      ((if A.erase b = D.erase b then spectators C z F G *
        densityBlock i (F z) (G z) (decide (b ∈ A)) (decide (b ∈ D)) else 0 : ℤ) : ℂ) := by
  simp only [pairD,number_ring hz,number_pin,densityBlock]
  by_cases a : b ∈ A <;> by_cases d : b ∈ D <;> by_cases e : A.erase b = D.erase b
  all_goals
    simp only [a,d,↓reduceIte,decide_true,decide_false,bra_zero_left,bra_zero_right,
      bra_split hz ha hd,spectators_left,spectators_right,change_self]
    simp only [both_iff A D b,a,d,e]
    simp <;> ring

end Kagome.Endpoint.Tile

