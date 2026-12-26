import Kagome.Endpoint.TileSumDefs
import Kagome.Endpoint.TileLabelsNorm
import Kagome.Endpoint.RingGeometryFaces

/-! Diagonal physical contractions on all translated ring configurations. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Tile
open Finset Certificate
variable {u v : Row} {a b : Pos} {C : Finset Pos} {w v' : List Token}


open RingGeometry (key front back key_front key_back three six)

def rowGram (C : Finset Pos) (w v : List Token) : ℤ :=
  if bridges w = bridges v then ∏ z ∈ C, gram (label w z) (label v z) else 0

theorem rowGram_self (C : Finset Pos) (w : List Token) :
    rowGram C w w = ∏ z ∈ C, weight (label w z) := by
  rw [rowGram,if_pos rfl]
  rfl

private theorem side_density (j k : Fin 64) :
    (∑ i : Fin 6, Local.triangle Local.density i j k false false) =
      gram j k * (2 * (Packed.pairCount j : ℤ)) := by
  have e (F : ℕ → ℤ) : ∑ i : Fin 6, F i.val = ((List.range 6).map F).sum := by
    rw [Fin.sum_univ_eq_sum_range,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rw [e (fun i => Local.triangle Local.density i j k false false),
    Local.density_blocks,gram_table]
  split <;> ring

theorem ringP_total (C : Finset Pos) (w v : List Token) :
    totalPair C ringP w v = rowGram C w v *
      (2 * ∑ z ∈ C, (Packed.pairCount (label w z) : ℤ)) := by
  by_cases h : bridges w = bridges v
  · rw [totalPair,rowGram,if_pos h,mul_sum,mul_sum]
    apply sum_congr rfl
    intro z hz
    simp only [ringP,h,if_true,← mul_sum]
    rw [side_density ⟨_,label_lt w z⟩ ⟨_,label_lt v z⟩]
    rw [← mul_assoc,restGram,prod_erase_mul _ _ hz]
  · simp [totalPair,ringP,rowGram,h]

private theorem key_cases (z : Pos) (i : Fin 6) (b : Pos × Fin 3) :
    key z i = b ↔ (z = b.1 ∧ i = front b.2) ∨
      (z = b.1.plus (step b.2) ∧ i = back b.2) := by
  constructor
  · rintro rfl
    rcases six i with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [key,front,back,Pos.minus,Pos.plus,Fin.ext_iff]
  · rcases b with ⟨b,j⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact key_front _ _
    · exact key_back _ _

private theorem key_indicator (z : Pos) (i : Fin 6) (b : Pos × Fin 3) :
    (if key z i = b then (1 : ℤ) else 0) =
       (if z = b.1 then if i = front b.2 then 1 else 0 else 0) +
       (if z = b.1.plus (step b.2) then if i = back b.2 then 1 else 0 else 0) := by
  simp only [key_cases]
  have ne : front b.2 ≠ back b.2 := by
    intro e
    have f := congrArg Fin.val e
    simp [front,back] at f
  by_cases h : i = front b.2
  · simp [h,ne]
  by_cases g : i = back b.2 <;> simp [h,g,Ne.symm ne]

private theorem key_count (B : Finset (Pos × Fin 3)) (h : RingGeometry.Internal C B) :
    (∑ z ∈ C, ∑ i : Fin 6, if key z i ∈ B then (1 : ℤ) else 0) = 2 * B.card := by
  have e (z : Pos) (i : Fin 6) :
      (if key z i ∈ B then (1 : ℤ) else 0) =
      ∑ b ∈ B, if key z i = b then (1 : ℤ) else 0 := by simp
  simp_rw [e]
  simp_rw [sum_comm (s:=univ) (t:=B)]
  rw [sum_comm (s:=C) (t:=B)]
  have two (b) (hb : b ∈ B) :
      (∑ z ∈ C, ∑ i : Fin 6, if key z i = b then (1 : ℤ) else 0) = 2 := by
    simp only [key_indicator,sum_add_distrib]
    have every (x : Pos) (i : Fin 6) (hx : x ∈ C) :
        (∑ z ∈ C, ∑ j : Fin 6, if z = x then if j = i then (1 : ℤ) else 0 else 0) = 1 := by
      rw [sum_eq_single_of_mem x hx]
      · simp
      · intro z _ hz
        simp [hz]
    rw [every _ _ (h b hb).1,every _ _ (h b hb).2]
    rfl
  rw [sum_congr rfl two,sum_const,nsmul_eq_mul,mul_comm]

theorem bridgeD_total (h : RingGeometry.Internal C (bridges w)) (v : List Token) :
    totalPair C bridgeD w v = rowGram C w v * (2 * (bridges w).card) := by
  by_cases e : bridges w = bridges v
  · rw [totalPair,rowGram,if_pos e,← key_count _ h,mul_sum]
    apply sum_congr rfl
    intro z hz
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases p : key z i ∈ bridges w
    · rw [bridgeD,if_pos ⟨e,p⟩,if_pos p,mul_one,restGram]
      exact prod_erase_mul _ (fun y => gram (label w y) (label v y)) hz
    · simp [bridgeD,p]
  · simp [totalPair,bridgeD,rowGram,e]

end Kagome.Endpoint.Tile
