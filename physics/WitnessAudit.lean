import Kagome.Endpoint.Realize
import Kagome.Endpoint.CellReturn
import evaluations.Results

/-! Explicit finite-size estimates for guarded square packets. First
derive the chart bounds from the checked token ranges. Next specialize
the bounds to the two evaluated coefficients and their limiting prices. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000
noncomputable section
namespace Kagome.Endpoint
open Spin Finset Variational Certificate
open Plateau (Spins cellsOf)

namespace Tile
open RingGeometry Certificate.Packet
variable {s : Sheet} {k n : ℕ}

private theorem token_box {a z : Pos} {u : Row} {t : Token}
    (ha : a ∈ anchors k) (hu : Replay.Canonical Local.sparseTables.weights u)
    (ht : t ∈ word u a) (hz : z = t.pos ∨ ∃ i : Fin 3, z = t.pos.plus (step i)) :
    Opening.Box (3*k+20) (-(k:ℤ)-6,-8) (centre z) := by
  rw [mem_anchors] at ha
  simp [inside,onAxis] at ha
  simp only [word,Certificate.translate,Array.toList_map,List.mem_map] at ht
  obtain ⟨x,hx,rfl⟩ := ht
  have hv := hu.2.2.2.2.1 x hx
  unfold Replay.validToken at hv
  rcases hz with rfl | ⟨i,rfl⟩
  · simp [Opening.Box,centre,Pos.fine,Pos.plus,Token.move]
    omega
  · rcases three i with rfl|rfl|rfl <;>
      simp [Opening.Box,centre,Pos.fine,Pos.plus,Token.move,step] <;> omega

theorem chart_box (h : ExactColumns s) (k : ℕ) :
    ∀ z ∈ centres (chart s k), Opening.Box (3*k+20) (-(k:ℤ)-6,-8) z := by
  intro z hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw,hw'⟩ := mem_biUnion.mp hb
  obtain ⟨a,ha,hwmap⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hwmap
  rcases mem_union.mp hw' with h₁ | h₂
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp h₁
    exact token_box ha (canonical h u hu) (List.mem_toFinset.mp ht) (.inl rfl)
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h₂
    exact token_box ha (canonical h u hu) (mem_bridges.mp hp) (.inr ⟨p.2,rfl⟩)

/-- The crystal is restored outside the chart. The box constrains only
its ring centres, so no second margin is needed for the bridge sites. -/
theorem periodic_box (h : ExactColumns s) (hd : 0 < s.D) (hk : 0 < k) (Δ : ℝ)
    (fit : 3*k+20 ≤ side n) : packetPrice s Δ k ∈ periodic n 1 Δ := by
  let w := patch h hd hk Δ
  let d := side_three n
  let x : Sq (side n) := 0
  have inj : Set.InjOn (point x) w.C := CellReturn.injection x fit (chart_box h k)
  let C := w.C.image (point x)
  let R := cellsOf (hue d) 0 \ C
  have hc : C.card = w.C.card := card_image_iff.mpr inj
  have mono : ∀ y ∈ C, hue d y = 0 := fun _ h => w.colour x d (map_zero _) h
  have sub : C ⊆ cellsOf (hue d) 0 := fun y h => mem_filter.mpr ⟨mem_univ _, mono y h⟩
  have rest : ∀ y ∈ R, hue d y = 0 := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have dis : Disjoint C R := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have apart := separate (hue d) (hue_ex d) (hue_ey d) (w.guarded x)
    (rings_covers (ex (side n)) (ey (side n)) R) dis
    (fun y h z k => (mono y h).trans (rest z k).symm)
  have all := (CellReturn.transfer d x w inj).plus
    (remaining_rings _ _ R Δ (hue d) (hue_ex d) (hue_ey d) rest) apart
  have count : w.C.card + 1 + R.card = volume n / 9 + 1 := by
    have hr : R.card + C.card = (cellsOf (hue d) 0).card := card_sdiff_add_card_eq_card sub
    have hq := Plateau.spin_count (ex (side n)) (hue d) (hue_ex d) 0
    unfold volume
    omega
  rw [count, add_zero] at all
  exact ⟨_, all⟩


theorem finite_box {Δ : ℝ} (hΔ : -(1/2) ≤ Δ) (h : ExactColumns s) (hd : 0 < s.D)
    (hk : 0 < k) (fit : 3*k+20 ≤ side n) :
    finiteWidth n Δ ≤ E n 1 Δ ∧ E n 1 Δ ≤ packetPrice s Δ k := by
  have trial := periodic_box h hd hk Δ fit
  have lb : BddBelow (periodic n 1 Δ) := ⟨0,fun _ hu => periodic_nonneg hΔ hu⟩
  exact ⟨finite_le_E hΔ ⟨_,trial⟩,csInf_le lb trial⟩

#print axioms finite_box
#print axioms chart_box
#print axioms periodic_box
end Tile
end Kagome.Endpoint

namespace Kagome.Endpoint.Witness
open Variational Certificate Certificate.Evaluated Filter Topology

theorem triangle_limit :
    Tendsto (rowPrice Packed.triangle 1) atTop (𝓝 (444281162/2700549781)) := by
  rw [show rowPrice Packed.triangle 1 = packetPrice small 1 from
        funext (rowPrice_eq triangle_closed 1), ← small_price_real]
  exact packetPrice_tends small 1

theorem mobile_limit :
    Tendsto (rowPrice Packed.mobile 1) atTop (𝓝 (36264323207558/284487583090485)) := by
  rw [show rowPrice Packed.mobile 1 = packetPrice large 1 from
        funext (rowPrice_eq mobile_closed 1), ← large_price_real]
  exact packetPrice_tends large 1

theorem mobile_threshold {k : ℕ} (hk : 0 < k) :
    rowPrice Packed.mobile 1 k < 51/400 ↔ 28208 ≤ k := by
  rw [show rowPrice Packed.mobile 1 k = packetPrice large 1 k from rowPrice_eq mobile_closed 1 k]
  exact threshold hk

theorem bulk_of_mobile (r : RowRealization Packed.mobile 28208) :
    bulkWidth 1 < 51/400 :=
  bulk_28208 (RowRealization.packet (s:=large) r mobile_closed)

theorem bulk_of_family (states : ∀ᶠ k in atTop, Nonempty (RowRealization Packed.mobile k)) :
    bulkWidth 1 ≤ ε 1 1 ∧ ε 1 1 ≤ 36264323207558/284487583090485 ∧
    (36264323207558/284487583090485:ℝ) < 51/400 :=
  upper_large (states.mono fun _ h => h.map (fun a =>
    RowRealization.packet (s:=large) a mobile_closed))

theorem triangle_cutoff {n : ℕ} (h : 1185 ≤ side n) :
    finiteWidth n 1 ≤ E n 1 1 ∧ E n 1 1 < 1/6 := by
  have est := Tile.finite_box (Δ:=1) (by norm_num) triangle_closed small_positive
    (by decide : 0 < 388) (n:=n) (by omega)
  refine ⟨est.1,est.2.trans_lt ?_⟩
  rw [packet_one,small_square (by decide : 1 ≤ 388),small_data.2.1]
  norm_num

theorem mobile_short {n : ℕ} (h : 126 ≤ side n) :
    finiteWidth n 1 ≤ E n 1 1 ∧ E n 1 1 < 3/20 := by
  have est := Tile.finite_box (Δ:=1) (by norm_num) mobile_closed large_positive
    (by decide : 0 < 35) (n:=n) (by omega)
  refine ⟨est.1,est.2.trans_lt ?_⟩
  rw [large_polynomial (by decide : 3 ≤ 35)]
  norm_num

/-- A sufficient compatible side for a single packet attaining the strict bound. -/
theorem mobile_cutoff {n : ℕ} (h : 84645 ≤ side n) :
    finiteWidth n 1 ≤ E n 1 1 ∧ E n 1 1 < 51/400 := by
  have hk : 0 < (28208 : ℕ) := by decide
  have est := Tile.finite_box (Δ:=1) (by norm_num) mobile_closed large_positive hk
    (n:=n) (by omega)
  exact ⟨est.1,est.2.trans_lt ((threshold hk).mpr le_rfl)⟩

#print axioms triangle_cutoff
#print axioms mobile_short
#check triangle_cutoff
#check mobile_short
#print axioms mobile_cutoff
#check mobile_cutoff
#print axioms triangle_limit
#print axioms mobile_limit
#print axioms mobile_threshold
#print axioms bulk_of_mobile
#print axioms bulk_of_family
#check mobile_threshold
#check bulk_of_mobile
#check bulk_of_family

end Kagome.Endpoint.Witness

