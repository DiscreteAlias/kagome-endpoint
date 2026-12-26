import Kagome.Endpoint.CellReturn

/-!
The selected cells are placed by position, even if several have the same
energy and number. An arbitrary list of signed excesses is admissible at
the source. Only positive-excess charts travel to the target.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.CellReturn
open Spin Finset Variational Filter
open Plateau (Spins)
open Kagome.Fixed.Packing (Point unpair unpair_injective Repacking slotSide cellRings
  cellSide cellSide_fit cellSide_compatible slotSide_pos cellCharge)
open Opening (Box ink)
variable {M m n : ℕ} {Δ e : ℝ} {C : Finset Plane} {S : Finset (Spins Plane)}
  {u : Plane}

abbrev width (n m : ℕ) := cellSide (side n) (slotSide m)

theorem selected [NeZero M] (dm : 3 ∣ M) (hm : 0 < m)
    (hle : width n m ≤ M)
    (hc : ∀ z ∈ C, Box (width n m) u z ∧ ink z = 0)
    (cover : Covers eastStep northStep C S) (card : C.card = cellRings (side n) m)
    {xs ys : List Cell}
    (rep : Repacking m (slotSide m) (cellRings (side n) m) (Kagome.Fixed.Packing.rings (side n))
      Cell.number Cell.energy xs ys)
    (att : ∀ c ∈ xs, ∃ x : Sq M,
      Attains (ex M) (ey M) Δ (S.image (siteMap x)) c.number c.energy) :
    (ys.map Cell.energy).sum ∈ periodic n m Δ := by
  let w := width n m
  let d := side_three n
  have fit : slotSide m * w ≤ side n := (cellSide_fit (slotSide_pos hm)).1
  have le : w ≤ side n := le_trans (Nat.le_mul_of_pos_left w (slotSide_pos hm)) fit
  let slot := unpair rep.fit
  let base := fun i : Fin ys.length => Density.base (side n) w (slot i)
  let y := fun i => base i - reducePoint (side n) u
  let B := fun i => C.image (point (y i))
  let V := fun i => S.image (siteMap (y i))
  have one (i : Fin ys.length) : Covers (ex (side n)) (ey (side n)) (B i) (V i) ∧
      Attains (ex (side n)) (ey (side n)) Δ (V i) ys[i.val].number ys[i.val].energy := by
    have hi := List.getElem_mem (l:=ys) i.isLt
    have h := rep.selection.positive _ hi
    unfold cellCharge at h
    obtain ⟨x,hx⟩ := att _ (rep.selection.sublist.subset hi)
    exact move dm d x (y i) hle le hc cover (by omega) hx
  have bcard (i : Fin ys.length) : (B i).card = cellRings (side n) m :=
    (card_image_iff.mpr (injection (y i) le (fun z h => (hc z h).1))).trans card
  have guarded : Stitch.Guarded (ex (side n)) (ey (side n)) (hue d)
      (-hue d (reducePoint (side n) u)) univ B V := by
    refine ⟨?_,?_,fun i _ => (one i).1⟩
    · intro i _ z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      have hz : hue d (base i) = 0 := Density.base_colour d (cellSide_compatible _ _) (slot i)
      rw [Opening.point_ink,(hc p hp).2,add_zero]
      unfold y
      rw [map_sub,hz,zero_sub]
    · intro i _ j _ ne
      have h : slot i ≠ slot j := fun eq => ne (unpair_injective rep.fit eq)
      exact Disjoint.mono (place (base i) (fun z h => (hc z h).1))
        (place (base j) (fun z h => (hc z h).1)) (Density.disjoint_boxes fit h)
  rw [Convergence.ring_count] at rep
  obtain ⟨_,_,_,_,X,_,done⟩ := Stitch.selected (hue_ex d) (hue_ey d) rep guarded bcard
    (fun i => (one i).2)
  exact ⟨X, done⟩

theorem inward [NeZero M] {ι : Type} (dm : 3 ∣ M) (hm : 0 < m)
    (hΔ : -(1/2) ≤ Δ) (hle : width n m ≤ M)
    (hc : ∀ z ∈ C, Box (width n m) u z ∧ ink z = 0)
    (cover : Covers eastStep northStep C S) (card : C.card = cellRings (side n) m)
    (small : S.card ≤ 9 * cellRings (side n) m)
    (I : Finset ι) (x : ι → Sq M) (k : ι → ℕ) (p : ι → ℝ)
    (count : (∑ i ∈ I, k i) = I.card * cellRings (side n) m + m)
    (cost : (∑ i ∈ I, p i) ≤ e)
    (att : ∀ i ∈ I, Attains (ex M) (ey M) Δ (S.image (siteMap (x i))) (k i) (p i)) :
    Inward (side n) m (periodic n m Δ) e := by
  let f (i : ι) : Cell := ⟨k i,p i⟩
  let xs := I.toList.map f
  have ok (c : Cell) (hc : c ∈ xs) : ∃ y : Sq M,
      Attains (ex M) (ey M) Δ (S.image (siteMap y)) c.number c.energy := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact ⟨x i,att i (mem_toList.mp hi)⟩
  refine ⟨xs, ?_, ?_, ?_, ?_, fun ys rep => selected dm hm hle hc cover card rep ok⟩
  · simpa only [xs,List.map_map,List.length_map,length_toList,sum_map_toList,
      Function.comp_def,f] using count
  · intro c h
    obtain ⟨y,hy⟩ := ok c h
    exact (count_le hy).trans (card_image_le.trans small)
  · intro c h
    obtain ⟨y,hy⟩ := ok c h
    exact Stitch.cost_nonnegative hΔ hy
  · simpa only [xs,List.map_map,sum_map_toList,Function.comp_def,f] using cost

end Kagome.Endpoint.CellReturn
