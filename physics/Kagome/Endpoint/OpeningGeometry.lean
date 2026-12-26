import Kagome.Endpoint.OpeningTests
import Kagome.Endpoint.OpeningOffsets

/-!
# Passage on a rectangle supplies all tests

The up triangle at each station contains a vertex of the first colour.
Its occupied incident spin has one of nine possible up anchors. Every
spin at those anchors starts in the tested rectangle, so its two colours
are forced whenever it is occupied.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.OpeningTests
open Finset LocalSpin Localization
open Kagome.Fixed.Projection (Colour)
open Kagome.Fixed.Projection.Torus
open Variational (Sq Plane ex ey point reducePoint eastStep northStep reduce_e reduce_n)
open Color (Paint Hue EdgeType Touch HasColor corners)
open Projection.Periodic (up Site)

variable {M : ℕ} [NeZero M]

private theorem paint_iff (p : Paint (ex M) (ey M)) (x : Vertex M) (a : Colour) :
    p.hue (vertex M x) = (a.val : Hue) ↔ colour x = a := by
  rw [← paint_vertex p x]
  constructor
  · intro h
    rw [h]
    exact Fin.ext (ZMod.val_natCast_of_lt a.isLt)
  · intro h
    rw [← h]
    exact (ZMod.natCast_zmod_val _).symm

private theorem has_of_pass (p : Paint (ex M) (ey M)) (b : Vertex M)
    {a : Colour} {s : Sample M} {j : Edge M} (hs : s j = true)
    (h : (model M b).Pass s j.1 a) : HasColor p (site M j) (a.val : Hue) := by
  obtain ⟨y,hy,ha⟩ := h.1 j ⟨.inl rfl,hs⟩
  exact (Color.has_iff p _ _).mpr ⟨vertex M y,(touch_iff y j).mpr hy,(paint_iff p y a).mpr ha⟩

private theorem offset_exists {z : Plane} (hx : z.1.natAbs ≤ 1) (hy : z.2.natAbs ≤ 1) :
    ∃ r : I, δ r = z := by
  refine ⟨(⟨(z.1+1).toNat,by omega⟩,⟨(z.2+1).toNat,by omega⟩),?_⟩
  apply Prod.ext <;> simp only [δ] <;> omega

omit [NeZero M] in
private theorem corner_offset {x y : Sq M}
    (hy : y ∈ corners (ex M) (ey M) (x,false)) :
    ∃ z : Plane, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 ∧ y = point x z := by
  simp [corners] at hy
  rcases hy with rfl|rfl|rfl
  · exact ⟨0,by simp [point]⟩
  · exact ⟨eastStep,by simp [eastStep],by simp [eastStep],by simp [eastStep],
      by simp [eastStep],by simp [point,reduce_e]⟩
  · exact ⟨northStep,by simp [northStep],by simp [northStep],by simp [northStep],
      by simp [northStep],by simp [point,reduce_n]⟩

omit [NeZero M] in
private theorem anchor_offset {x y : Sq M} {e : Site (Sq M)}
    (hy : y ∈ corners (ex M) (ey M) (x,false)) (ht : Touch (ex M) (ey M) e y) :
    ∃ r : I, up e = point x (δ r) := by
  obtain ⟨z,hx,lx,hz,lz,rfl⟩ := corner_offset hy
  rcases ht.anchor with h|h|h
  · obtain ⟨r,hr⟩ := offset_exists (z := z) (by omega) (by omega)
    exact ⟨r,by rw [hr,h]⟩
  · obtain ⟨r,hr⟩ := offset_exists (z := z-eastStep)
      (by simp only [Prod.fst_sub,eastStep]; omega) (by simp only [Prod.snd_sub,eastStep]; omega)
    exact ⟨r,by rw [hr,h,point,point,map_sub,reduce_e,add_sub_assoc]⟩
  · obtain ⟨r,hr⟩ := offset_exists (z := z-northStep)
      (by simp only [Prod.fst_sub,northStep]; omega) (by simp only [Prod.snd_sub,northStep]; omega)
    exact ⟨r,by rw [hr,h,point,point,map_sub,reduce_n,add_sub_assoc]⟩

private theorem in_rect (b : Vertex M) (i : Bool) {k : ℕ} (hk : k < M/128)
    (r : I) (j : Edge M) (hu : up (site M j) = point (station (start b i) k) (δ r)) :
    rect b i j.1 := by
  have ht := (touch_iff j.1 j).mpr (.inl rfl)
  have hf := (Color.anchor_face (ex M) (ey M) (site M j) _).mpr hu
  obtain ⟨z,hx,lx,hz,lz,h⟩ := corner_offset (Color.touch_face _ _ _ _ hf _ ht)
  apply station_rect b i hk (z := δ r + z)
  · simp only [δ,Prod.fst_add]; omega
  · simp only [δ,Prod.snd_add]; omega
  · rw [h,point,point,point,map_add,add_assoc]

theorem twoPass_test (p : Paint (ex M) (ey M)) (b : Vertex M) (c : Test)
    (s : Sample M) (h : twoPass M b c s) {k : ℕ} (hk : k < M/128) :
    TestAt p (c.2.1.1.val : Hue) (c.2.1.2.val : Hue)
      (fun r => point (station (start b c.1) k) (δ r)) (sample M s) := by
  constructor
  · let x := station (start b c.1) k
    obtain ⟨z,⟨hz,hue⟩,_⟩ := Color.rainbow p (x,false) (c.2.1.1.val : Hue)
    obtain ⟨y,rfl⟩ := (vertex M).surjective z
    obtain ⟨v,hx,lx,hy,ly,eq⟩ := corner_offset hz
    have hr := station_rect b c.1 hk (z := v) (by omega) (by omega) eq
    obtain ⟨j,⟨hj,hs⟩,_⟩ := (h.1 y hr).2 ((paint_iff p y c.2.1.1).mp hue)
    obtain ⟨r,he⟩ := anchor_offset hz ((touch_iff y j).mpr hj)
    exact ⟨r,site M j,(site_mem s j).mpr hs,he⟩
  · intro r e he hu
    obtain ⟨j,rfl⟩ := (site M).surjective e
    have hs := (site_mem s j).mp he
    have hr := in_rect b c.1 hk r j hu
    have ha := has_of_pass p b hs (h.1 _ hr)
    have hd := has_of_pass p b hs (h.2 _ hr)
    have ne : (c.2.1.1.val : Hue) ≠ c.2.1.2.val := by
      intro eq
      apply c.2.2
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt c.2.1.1.isLt, ZMod.val_natCast_of_lt c.2.1.2.isLt]
        using congrArg ZMod.val eq
    unfold HasColor at ha hd
    unfold EdgeType
    grind

end Kagome.Endpoint.OpeningTests
