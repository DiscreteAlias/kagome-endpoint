import Kagome.Endpoint.TileWave
import Kagome.Endpoint.TileLocalBlocks

/-! Action on product waves in the actual spin occupation basis.
No basis truncation is used when a site is raised. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
noncomputable section
namespace Kagome.Endpoint.Tile
open Spin Finset Variational Certificate
open Plateau (Spins)
open RingGeometry
open scoped Classical ComplexConjugate

variable {C : Finset Pos} {A B : Finset BondKey} {z : Pos} {t : Conf}

/-- Replace only the mode on the active ring. -/
def changeAt (z : Pos) (f : Mode) (F : Pos → Mode) : Pos → Mode :=
  fun y => if y = z then f else F y

theorem change_same (z : Pos) (F : Pos → Mode) : changeAt z (F z) F = F := by
  funext y
  by_cases h : y = z <;> simp [changeAt,h]

private theorem read_pin (b : BondKey) (t : Conf) (y : Pos) :
    read (insert (pin b) t) y = read t y := by
  apply bits_ext
  intro i
  rw [Bool.eq_iff_iff,read_at,read_at,mem_insert]
  simp only [pin,ring_ne_bridge,false_or]

private theorem read_other {y : Pos} (ne : y ≠ z) (s : Fin 6) (t : Conf) :
    read (insert (ring z s) t) y = read t y := by
  apply bits_ext
  intro i
  rw [Bool.eq_iff_iff,read_at,read_at,mem_insert,ring_inj]
  simp [ne]

set_option maxHeartbeats 8000000 in
private theorem bit_insert : ∀ (m : Fin 64) (s i : Fin 6),
    Local.occupied (Local.inserted m s % 64) i = true ↔
      i = s ∨ Local.occupied m i = true := by
  decide +kernel

private theorem read_here (z : Pos) (s : Fin 6) (t : Conf) :
    read (insert (ring z s) t) z = ⟨Local.inserted (read t z) s % 64,by omega⟩ := by
  apply bits_ext
  intro i
  rw [Bool.eq_iff_iff,read_at,mem_insert,ring_inj]
  have q := bit_insert (read t z) s i
  rw [read_at] at q
  simpa only [true_and] using q.symm

private theorem valid_ring (h : z ∈ C) (s : Fin 6) :
    Valid C A (insert (ring z s) t) ↔ Valid C A t := by
  unfold Valid
  rw [insert_subset_iff,and_iff_right ((mem_ring s).mpr h)]
  have he (b : BondKey) : pin b ≠ ring z s := Ne.symm (ring_ne_bridge _ _ _ _)
  simp only [mem_insert,he,false_or]

private theorem valid_pin {b : BondKey} (hb : b ∈ A) (out : pin b ∉ t) :
    Valid C A (insert (pin b) t) ↔ Valid C (A.erase b) t := by
  constructor
  · intro h
    constructor
    · intro x hx
      rcases mem_union.mp (h.1 (mem_insert_of_mem hx)) with hr | hd
      · exact mem_union_left _ hr
      obtain ⟨d,hda,rfl⟩ := mem_image.mp hd
      refine mem_union_right _ (mem_image.mpr ⟨d,mem_erase.mpr ⟨?_,hda⟩,rfl⟩)
      intro eq
      subst d
      exact out hx
    · intro d hd
      obtain ⟨ne,hd⟩ := mem_erase.mp hd
      exact (mem_insert.mp (h.2 d hd)).resolve_left (fun e => ne (pin_inj e))
  · intro h
    constructor
    · refine insert_subset_iff.mpr ⟨mem_bridge.mpr hb,?_⟩
      intro x hx
      rcases mem_union.mp (h.1 hx) with hr | hd
      · exact mem_union_left _ hr
      exact mem_union_right _ (image_mono _ (erase_subset b A) hd)
    · intro d hd
      by_cases e : d = b
      · rw [e]; exact mem_insert_self ..
      exact mem_insert_of_mem (h.2 d (mem_erase.mpr ⟨e,hd⟩))

private theorem wave_zero (h : z ∈ C) (A : Finset BondKey) (F : Pos → Mode)
    (e : F z (read t z) = 0) : wave C A F t = 0 := by
  unfold wave
  split
  · rw [prod_eq_zero h e,Int.cast_zero]
  · rfl

theorem raise_ring (h : z ∈ C) (A : Finset BondKey) (F : Pos → Mode) (s : Fin 6) :
    raise (ring z s) (wave C A F) = wave C A (changeAt z (lower s (F z)) F) := by
  funext t
  rw [raise_apply]
  by_cases hs : ring z s ∈ t
  · rw [if_pos hs]
    exact (wave_zero h _ _ (by simp [changeAt,lower,read_at,hs])).symm
  rw [if_neg hs,wave,wave]
  simp only [valid_ring h]
  split
  · apply congrArg (fun x : ℤ => (x : ℂ))
    apply prod_congr rfl
    intro y _
    by_cases he : y = z
    · subst y
      simp only [changeAt,↓reduceIte,lower,read_at,hs,read_here]
    · simp [changeAt,he,read_other he]
  · rfl

theorem number_ring (h : z ∈ C) (A : Finset BondKey) (F : Pos → Mode) (s : Fin 6) :
    number (ring z s) (wave C A F) = wave C A (changeAt z (count s (F z)) F) := by
  funext t
  rw [number_apply]
  by_cases hs : ring z s ∈ t
  · rw [if_pos hs,wave,wave]
    split
    · apply congrArg (fun x : ℤ => (x : ℂ))
      apply prod_congr rfl
      intro y _
      by_cases he : y = z <;> simp [changeAt,he,count,read_at,hs]
    · rfl
  rw [if_neg hs]
  exact (wave_zero h _ _ (by simp [changeAt,count,read_at,hs])).symm

theorem raise_pin (C : Finset Pos) (A : Finset BondKey) (F : Pos → Mode) (b : BondKey) :
    raise (pin b) (wave C A F) = if b ∈ A then wave C (A.erase b) F else 0 := by
  funext t
  rw [raise_apply]
  by_cases hb : b ∈ A
  · rw [if_pos hb]
    by_cases m : pin b ∈ t
    · have no : ¬ Valid C (A.erase b) t := fun hh =>
        notMem_erase b A ((hh.pin_mem b).mp m)
      simp [wave,m,no]
    · simp only [m,↓reduceIte,wave,valid_pin hb m,read_pin]
  · have no : ¬ Valid C A (insert (pin b) t) := fun hh =>
      hb ((hh.pin_mem b).mp (mem_insert_self ..))
    simp [hb,wave,no]

theorem number_pin (C : Finset Pos) (A : Finset BondKey) (F : Pos → Mode) (b : BondKey) :
    number (pin b) (wave C A F) = if b ∈ A then wave C A F else 0 := by
  funext t
  rw [number_apply]
  by_cases v : Valid C A t
  · simp only [v.pin_mem b]
    split <;> rfl
  · by_cases hb : b ∈ A <;> simp [wave,v,hb]
end Kagome.Endpoint.Tile

