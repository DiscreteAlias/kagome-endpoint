import Kagome.Endpoint.RingGeometryFaces
import Kagome.Endpoint.RingGeometrySector
/-!
Fine plane coordinates for the hexagonal ring masks and their bridges.
A ring at coarse z is centred at (z.x - z.y,z.x + 2*z.y).
Its six spins are numbered counterclockwise starting at the east ray.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.RingGeometry
open Spin Finset Variational
open Plateau (Spins Cells first second third)
open Projection.Periodic (up down incidents torus)
open Certificate (Pos step)

def sideCost (S : Finset (Spins Plane)) (p : PatchState) (Δ : ℝ) (z : Pos) (s : Fin 6) :=
  localCost S p Δ (ring z s) (ring z (next s)) (edge z s)

set_option maxHeartbeats 3500000 in
theorem side_cost (S : Finset (Spins Plane)) (p : PatchState) (Δ : ℝ) (z : Pos) (s : Fin 6) :
    localCost S p Δ (first northStep (face z s)) (second eastStep (face z s)) (third (face z s))
      = sideCost S p Δ z s := by
  unfold sideCost
  rcases six s with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [cost_rotate, cost_swap]
    rfl
  · rw [cost_rotate, cost_rotate]
    congr 1 <;> simp [face,ring,edge,bridge,key,first,second,east,north,
      eastStep,northStep,Prod.ext_iff]
  · rw [cost_swap]
    rfl
  · congr 1 <;> simp [face,ring,next,edge,bridge,key,first,second,third,east,north,Variational.diag,
      step,Pos.minus,centre,Pos.fine,eastStep,northStep,Prod.ext_iff]
    omega
  · rw [cost_swap,cost_rotate]
    congr 1
    simp [face,edge,bridge,key,first,east,
      step,Pos.minus,centre,Pos.fine,eastStep,northStep,Prod.ext_iff]
    omega
  · rw [cost_rotate]
    congr 1 <;> simp [face,ring,next,edge,bridge,key,first,second,east,north,
      step,Pos.minus,centre,Pos.fine,eastStep,northStep,Prod.ext_iff]
    omega

theorem cost_sides {C : Finset Pos} {B : Finset (Pos × Fin 3)} (h : Internal C B)
    (p : PatchState) (Δ : ℝ) (hs : Sector ((centres C).card + 1) p) :
    2 * unscaled (centres C) (support C B) p Δ =
      ∑ z ∈ C, ∑ s : Fin 6, sideCost (support C B) p Δ z s := by
  rw [cost_faces _ _ _ _ hs,sum_faces h]
  simp only [side_cost]
end Kagome.Endpoint.RingGeometry

