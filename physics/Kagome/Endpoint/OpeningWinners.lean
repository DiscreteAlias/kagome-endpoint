import Kagome.Endpoint.LocalSpinMap
import Kagome.Quantum.Bulk

/-!
# Local winners on the occupation grid

The periodic test for an edge is made at the anchor of its up face.
That anchor is within one step of either endpoint, so passage on the
chosen ball supplies all six incidence tests at its centre.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.LocalSpin
open Finset Localization
open Kagome.Fixed.Projection (Colour)
open Kagome.Fixed.Projection.Torus
open Variational (Sq ex ey)
open Color (Paint Hue Touch)
open Color.Bulk (tau)
open scoped Classical

variable {M : ℕ} [NeZero M] (p : Paint (ex M) (ey M)) (s : Sample M)

def exceptional : List (Vertex M) :=
  (univ.filter fun x => Color.Defect p (sample M s) tau (vertex M x)).toList

@[simp] theorem mem_exceptional (x : Vertex M) :
    x ∈ exceptional p s ↔ Color.Defect p (sample M s) tau (vertex M x) := by simp [exceptional]

def label (a : Hue) : Colour := ⟨a.val,a.val_lt⟩

theorem paint_vertex (x : Vertex M) : label (p.hue (vertex M x)) = colour x := by
  have e : vertex M x = (x.1.val : ℤ) • ex M + (x.2.val : ℤ) • ey M := by
    apply Prod.ext <;> simp [vertex_apply,ex,ey,zsmul_eq_mul]
  rw [e,Color.hue_lift]
  apply Fin.ext
  change (((x.1.val : ℤ) : ZMod 3) - ((x.2.val : ℤ) : ZMod 3)).val = _
  rw [← Int.cast_sub]
  have h := ZMod.val_intCast (n := 3) ((x.1.val : ℤ) - x.2.val)
  unfold colour
  dsimp
  omega

theorem touch_iff (x : Vertex M) (j : Edge M) :
    Touch (ex M) (ey M) (site M j) (vertex M x) ↔ x = j.1 ∨ x = endpoint j := by
  change (vertex M x = Plateau.source (ex M) (ey M) (site M j) ∨
    vertex M x = Plateau.target (ex M) (ey M) (site M j)) ↔ _
  rw [site_source,site_target]
  simp

theorem pass_at {x : Vertex M} {a : Hue}
    (h : Color.PassBall p (sample M s) a (vertex M x) tau) :
    (model 1 x).Pass s x (label a) := by
  constructor
  · rintro j ⟨hi,hj⟩
    have near := ((touch_iff x j).mpr hi).close
    have hc := (h _ (near.mono (by decide))).2 _ ((site_mem s j).mpr hj) rfl
    obtain ⟨y,hy,he⟩ := (Color.has_iff _ _ _).mp hc
    obtain ⟨r,rfl⟩ := (vertex M).surjective y
    exact ⟨r,(touch_iff r j).mp hy,(paint_vertex p r).symm.trans (congrArg label he)⟩
  · intro hx
    have hc : p.hue (vertex M x) = a := by
      apply ZMod.val_injective
      exact congrArg Fin.val ((paint_vertex p x).trans hx)
    obtain ⟨i,⟨hi,hy⟩,unique⟩ := (h _ (.here _)).1 hc
    obtain ⟨j,rfl⟩ := (site M).surjective i
    refine ⟨j,⟨(touch_iff _ _).mp hy,(site_mem _ _).mp hi⟩,?_⟩
    rintro k ⟨h₁,h₂⟩
    exact (site M).injective (unique _ ⟨(site_mem s k).mpr h₂,(touch_iff _ _).mpr h₁⟩)

def winners : Winners s (exceptional p s) where
  winner x := label (Color.chosen p (sample M s) (vertex M x))
  pass x hx := pass_at p s ((Color.chosen_pass p _ _ tau).mpr
    (fun h => hx ((mem_exceptional p s x).mpr (.inl h))))
  east_eq x hx hy := congrArg label (Color.clean_edge p _ tau _
    (mt (mem_exceptional p s x).mpr hx) (mt (mem_exceptional p s _).mpr hy)
    (.inl (vertex_east x)))
  north_eq x hx hy := congrArg label (Color.clean_edge p _ tau _
    (mt (mem_exceptional p s x).mpr hx) (mt (mem_exceptional p s _).mpr hy)
    (.inr (.inr (.inl (vertex_north x)))))

end Kagome.Endpoint.LocalSpin
