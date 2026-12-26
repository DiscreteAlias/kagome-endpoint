import Kagome.Endpoint.TileSumBilinear

/-!
# From each translated pair to the three non-diagonal columns

The physical side sums over all centres of the patch. No reference to
active factors or focused words appears in the resulting summands. In
particular the reverse hop is evaluated independently at the same shift.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Tile
open Finset Certificate
open RingGeometry (key)

open RowSum
open scoped Classical
variable {a b : Pos} {rs : List Row} {C : Finset Pos}

private def cycleEntry (j k : ℕ) : ℤ :=
  ((List.range 6).map (fun i => Local.triangle Local.kinetic i j k false false)).sum

private theorem cycle_gate (w v : List Token) (z : Pos) :
    gate none none cycleEntry w v z = ∑ i : Fin 6, ringK w v z i := by
  have vanish (j : Fin 64) : cycleEntry 0 j = 0 ∧ cycleEntry j 0 = 0 := by
    obtain ⟨h,h',_⟩ := Local.omitted_blocks 0 j
    rw [Local.kinetic_blocks] at h h'
    exact ⟨h,h'⟩
  unfold gate
  simp only [picked,other,ringK]
  by_cases h : bridges w = bridges v
  · rw [show (∑ i : Fin 6, if bridges w = bridges v then
        Local.triangle Local.kinetic i (label w z) (label v z) false false else 0) =
        cycleEntry (label w z) (label v z) by
      unfold cycleEntry
      rw [sixsum]
      simp only [if_pos h]]
    by_cases l : label w z = 0
    · simp only [l,(vanish ⟨label v z,label_lt v z⟩).1,ite_self]
    by_cases r : label v z = 0
    · simp only [r,(vanish ⟨label w z,label_lt w z⟩).2,ite_self]
    exact if_pos ⟨l,r,h⟩
  · simp [h]

theorem kinetic_sum (can : ∀ u ∈ rs, Replay.Canonical Local.sparseTables.weights u)
    (ha : Fits C rs a) (hb : Fits C rs b) :
    6^C.card * Local.blockKinetic rs (b.minus a) =
      6^6 * rowPairs rs a b (totalPair C ringK) := by
  have e : over C (gate none none cycleEntry) = totalPair C ringK := by
    funext w v
    unfold over totalPair
    simp only [cycle_gate,mul_sum]
  rw [← e]
  exact collapse none none cycleEntry can ha hb

private def radialEntry (i : Fin 6) (j k : ℕ) : ℤ :=
  Local.triangle Local.density i j k true true -
    Local.triangle Local.density i j k false false

private theorem density_gate (i : Fin 6) :
    gate (some i) (some i) (radialEntry i) = fun w v z => radialD w v z i := by
  funext w v z
  have e : (key z i ∈ bridges w ∧ key z i ∈ bridges v ∧
        (bridges w).erase (key z i) = (bridges v).erase (key z i)) ↔
        (bridges w = bridges v ∧ key z i ∈ bridges w) := by
    constructor
    · rintro ⟨l,r,h⟩
      exact ⟨(insert_erase l).symm.trans ((congrArg (insert (key z i)) h).trans (insert_erase r)),l⟩
    · rintro ⟨h,l⟩
      exact ⟨l,h ▸ l,congrArg (fun s : Finset _ => s.erase (key z i)) h⟩
  simp only [gate,picked,other,radialD,radialEntry,e]

theorem density_sum (can : ∀ u ∈ rs, Replay.Canonical Local.sparseTables.weights u)
    (ha : Fits C rs a) (hb : Fits C rs b) :
    6^C.card * Local.blockDensity rs (b.minus a) =
      6^6 * rowPairs rs a b (totalPair C radialD) := by
  unfold Local.blockDensity
  apply combine
  intro i
  rw [← density_gate]
  exact collapse (some i) (some i) (radialEntry i) can ha hb

private def forwardEntry (i : Fin 6) (j k : ℕ) : ℤ :=
  Local.triangle Local.kinetic i j k true false

private def reverseEntry (i : Fin 6) (j k : ℕ) : ℤ :=
  Local.triangle Local.kinetic i j k false true

private theorem hop_gate (i : Fin 6) (w v : List Token) (z : Pos) :
    gate (some i) none (forwardEntry i) w v z +
    gate none (some i) (reverseEntry i) w v z = radialH w v z i := by
  have vanish (j : Fin 64) : forwardEntry i j 0 = 0 ∧ reverseEntry i 0 j = 0 := by
    have zero := (Local.omitted_blocks i j).2.2
    obtain ⟨f,r⟩ := Local.hopping_blocks i j 0
    exact ⟨f.symm.trans zero,r.symm.trans zero⟩
  simp only [gate,picked,other,radialH]
  congr 1
  · by_cases hv : label v z = 0
    · have hz : forwardEntry i (label w z) 0 = 0 := (vanish ⟨_,label_lt w z⟩).1
      unfold forwardEntry at hz ⊢
      simp [hv,hz]
    simp [hv,forwardEntry,and_comm]
  · by_cases hw : label w z = 0
    · have hz : reverseEntry i 0 (label v z) = 0 := (vanish ⟨_,label_lt v z⟩).2
      unfold reverseEntry at hz ⊢
      simp [hw,hz]
    simp [hw,reverseEntry,and_comm]

theorem hopping_sum (can : ∀ u ∈ rs, Replay.Canonical Local.sparseTables.weights u)
    (ha : Fits C rs a) (hb : Fits C rs b) :
    6^C.card * Local.blockHopping rs (b.minus a) =
      6^6 * rowPairs rs a b (totalPair C radialH) := by
  unfold Local.blockHopping
  apply combine
  intro i
  let d := b.minus a
  let f := kernel d (forwardEntry i)
  let g := kernel d (reverseEntry i)
  change 6^C.card * bi (listFor (some i) rs) (listFor none rs) (fun x y => f x y + g y x) = _
  rw [plus_bi _ _ f g, mul_add]
  unfold f g d
  rw [collapse _ _ _ can ha hb,collapse _ _ _ can ha hb,← mul_add,plus_pairs]
  have e : (fun w v => over C (gate (some i) none (forwardEntry i)) w v +
      over C (gate none (some i) (reverseEntry i)) w v) =
      over C (fun w v z => radialH w v z i) := by
    funext w v
    simp only [over,← sum_add_distrib,← mul_add,hop_gate]
  rw [e]

end Kagome.Endpoint.Tile
