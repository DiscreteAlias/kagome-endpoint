import Kagome.Endpoint.TileLocal
import Kagome.Endpoint.RingGeometry

/-! Matrix elements of each triangle, assembled from the one-site
operators on its two ring sites and the occupation of its bridge. -/
set_option autoImplicit false
noncomputable section
namespace Kagome.Endpoint.Tile
open Certificate
open RingGeometry (next)

def kineticBlock (s : Fin 6) (f g : Mode) (c z : Bool) : ℤ :=
  if c = z then
    dot (count s f) (count s g) + dot (count (next s) f) (count (next s) g) +
    (if c then dot f g else 0) +
    dot (lower s f) (lower (next s) g) + dot (lower (next s) f) (lower s g)
  else if c then dot f (lower s g) + dot f (lower (next s) g)
  else dot (lower s f) g + dot (lower (next s) f) g

def densityBlock (s : Fin 6) (f g : Mode) (c z : Bool) : ℤ :=
  if c = z then
    2 * (dot (count s f) (count (next s) g) +
      (if c then dot (count (next s) f) g + dot f (count s g) else 0))
  else 0

theorem count_dot (i : Fin 6) (f g : Mode) : dot (count i f) g = dot f (count i g) := by
  apply Finset.sum_congr rfl
  intro m _
  simp [count]

theorem dot_comm (f g : Mode) : dot f g = dot g f := by
  apply Finset.sum_congr rfl
  intro _ _
  exact mul_comm _ _

theorem next_val (s : Fin 6) : (next s).val = Local.nextSite s := rfl

private def flip (s : Fin 6) (m : Fin 64) : Fin 64 := ⟨Local.toggled m s % 64,by omega⟩

set_option maxHeartbeats 4000000 in
private theorem flip_flip : ∀ (s : Fin 6) (m : Fin 64), flip s (flip s m) = m := by
  decide +kernel

private def swapBit (s : Fin 6) : Fin 64 ≃ Fin 64 where
  toFun := flip s
  invFun := flip s
  left_inv := flip_flip s
  right_inv := flip_flip s

set_option maxHeartbeats 12000000 in
private theorem two_sites : ∀ (s : Fin 6) (m : Fin 64),
    Local.occupied (flip s m) s = !Local.occupied m s ∧
    Local.occupied (flip s m) (next s) = Local.occupied m (next s) ∧
    Local.occupied (flip (next s) m) (next s) = !Local.occupied m (next s) ∧
    Local.occupied (flip (next s) m) s = Local.occupied m s ∧
    (Local.occupied m s = false → Local.inserted m s % 64 = Local.inserted m s) ∧
    (Local.occupied m s = true → Local.inserted (flip s m) s % 64 = m.val) ∧
    (Local.occupied m (next s) = true →
      Local.inserted (flip (next s) m) (next s) % 64 = m.val) ∧
    (Local.occupied m (next s) = false →
      Local.inserted (flip s m) (next s) % 64 = Local.exchanged m s) ∧
    (Local.occupied m s = false →
      Local.inserted (flip (next s) m) s % 64 = Local.exchanged m s) := by
  decide +kernel


private theorem edge (s : Fin 6) (j k : ℕ) :
    ∑ m : Fin 64, Local.edgeH j k m s =
    dot (lower s (basisMode j)) (lower (next s) (basisMode k)) +
    dot (lower (next s) (basisMode j)) (lower s (basisMode k)) := by
  rw [dot,dot,← (swapBit s).sum_comp (fun m =>
      lower s (basisMode j) m * lower (next s) (basisMode k) m),
      ← (swapBit (next s)).sum_comp (fun m =>
      lower (next s) (basisMode j) m * lower s (basisMode k) m),
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  obtain ⟨a,b,c,d,_,e,f,g,h⟩ := two_sites s m
  simp only [swapBit,Equiv.coe_fn_mk,lower,basisMode,a,b,c,d,Local.edgeH,← next_val]
  by_cases ha : Local.occupied m s = true <;> by_cases hb : Local.occupied m (next s) = true <;>
    simp_all


theorem diagonal (s : Fin 6) (j k : ℕ) :
    ∑ m : Fin 64, Local.ringCount m s * (basis j m * basis k m) =
    dot (count s (basisMode j)) (count s (basisMode k)) +
    dot (count (next s) (basisMode j)) (count (next s) (basisMode k)) := by
  rw [dot,dot,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  unfold Local.ringCount count basisMode
  rw [← next_val]
  by_cases ha : Local.occupied m s = true <;> by_cases hb : Local.occupied m (next s) = true <;>
    simp [ha,hb]
  ring

theorem ring_hop (s : Fin 6) (j k : ℕ) :
    Local.ringSideH s j k =
    dot (count s (basisMode j)) (count s (basisMode k)) +
    dot (count (next s) (basisMode j)) (count (next s) (basisMode k)) +
    dot (lower s (basisMode j)) (lower (next s) (basisMode k)) +
    dot (lower (next s) (basisMode j)) (lower s (basisMode k)) := by
  rw [Local.ringSideH,← sum64]
  simp only [Local.sideH,Finset.sum_add_distrib,diagonal,edge,add_assoc]

theorem create (s : Fin 6) (j k : ℕ) :
    (matrixElement (.create s) j k).h =
    dot (basisMode j) (lower s (basisMode k)) +
      dot (basisMode j) (lower (next s) (basisMode k)) := by
  rw [Local.matrixElement_eq,Local.occupancy]
  dsimp only
  rw [← sum64,dot,dot,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have ins (i : Fin 6) :
      Local.insertH j k m i = basisMode j m * lower i (basisMode k) m := by
    by_cases hi : Local.occupied m i = true
    · simp [Local.insertH,lower,hi]
    · have eq := (two_sites i m).2.2.2.2.1 (Bool.not_eq_true _ |>.mp hi)
      simp [Local.insertH,lower,basisMode,hi,eq]
  simp [Local.maskH,Local.ends,← next_val,ins]

theorem ring_density (s : Fin 6) (j k : ℕ) :
    Local.ringSideP s j k = 2 * dot (count s (basisMode j)) (count (next s) (basisMode k)) := by
  rw [Local.ringSideP,← sum64,dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Local.edgeP,← next_val,count,basisMode]
  by_cases ha : Local.occupied m s = true <;> by_cases hb : Local.occupied m (next s) = true <;> simp [ha,hb]

theorem radial (s : Fin 6) (j k : ℕ) :
    (matrixElement (.radial s) j k).p = 2 * (
      dot (count (next s) (basisMode j)) (basisMode k) +
      dot (basisMode j) (count s (basisMode k))) := by
  rw [Local.matrixElement_eq,Local.occupancy]
  dsimp only
  rw [← sum64,dot,dot,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Local.maskP,Local.ends,← next_val,Local.densityP,count,basisMode,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil]
  by_cases ha : Local.occupied m s = true <;> by_cases hb : Local.occupied m (next s) = true <;> simp [ha,hb]
  ring


theorem triangle_kinetic (s : Fin 6) (j k : ℕ) (c z : Bool) :
    Local.triangle Local.kinetic s j k c z = kineticBlock s (basisMode j) (basisMode k) c z := by
  cases c <;> cases z
  · rw [(Local.triangle_empty s j k).1,ring_hop]
    simp [kineticBlock]
  · rw [(Local.triangle_remove s j k).1,create]
    simp only [kineticBlock,Bool.false_eq_true,↓reduceIte]
    rw [dot_comm (basisMode k),dot_comm (basisMode k)]
  · rw [(Local.triangle_create s j k).1,create]
    simp [kineticBlock]
  · rw [(Local.triangle_occupied s j k).1,ring_hop]
    simp only [kineticBlock,↓reduceIte,dot_basis]
    ring

theorem triangle_density (s : Fin 6) (j k : ℕ) (c z : Bool) :
    Local.triangle Local.density s j k c z = densityBlock s (basisMode j) (basisMode k) c z := by
  cases c <;> cases z
  · rw [(Local.triangle_empty s j k).2,ring_density]
    simp [densityBlock]
  · rw [(Local.triangle_remove s j k).2]
    simp [densityBlock]
  · rw [(Local.triangle_create s j k).2]
    simp [densityBlock]
  · rw [(Local.triangle_occupied s j k).2,ring_density,radial]
    simp only [densityBlock,↓reduceIte]
    ring

end Kagome.Endpoint.Tile

