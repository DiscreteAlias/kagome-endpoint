import Kagome.Endpoint.Bounds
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

def centre (z : Pos) : Plane := (z.fine.x,z.fine.y)

def ring (z : Pos) (s : Fin 6) : Spins Plane :=
  match s.val with
  | 0 => east (centre z)
  | 1 => north (centre z)
  | 2 => Variational.diag (centre z - eastStep)
  | 3 => east (centre z - eastStep)
  | 4 => north (centre z - northStep)
  | _ => Variational.diag (centre z - northStep)

def bridge (z : Pos) (s : Fin 3) : Spins Plane :=
  match s.val with
  | 0 => Variational.diag (centre z)
  | 1 => east (centre z + northStep - eastStep)
  | _ => north (centre z - eastStep)

def face (z : Pos) (s : Fin 6) : Cells Plane :=
  match s.val with
  | 0 => (centre z,false)
  | 1 => (centre z - eastStep,true)
  | 2 => (centre z - eastStep,false)
  | 3 => (centre z - eastStep - northStep,true)
  | 4 => (centre z - northStep,false)
  | _ => (centre z - northStep,true)

def next (s : Fin 6) : Fin 6 := ⟨(s.val + 1)%6, Nat.mod_lt _ (by decide)⟩
def prev (s : Fin 6) : Fin 6 := ⟨(s.val + 5)%6, Nat.mod_lt _ (by decide)⟩
def key (z : Pos) (s : Fin 6) : Pos × Fin 3 :=
  let i : Fin 3 := ⟨s.val%3,Nat.mod_lt _ (by decide)⟩
  (if s.val < 3 then z else z.minus (step i), i)
def edge (z : Pos) (s : Fin 6) := bridge (key z s).1 (key z s).2

def centres (C : Finset Pos) := C.image centre
def support (C : Finset Pos) (B : Finset (Pos × Fin 3)) : Finset (Spins Plane) :=
  (C ×ˢ univ).image (fun x => ring x.1 x.2) ∪ B.image (fun x => bridge x.1 x.2)

def Internal (C : Finset Pos) (B : Finset (Pos × Fin 3)) : Prop :=
  ∀ b ∈ B, b.1 ∈ C ∧ b.1.plus (step b.2) ∈ C

theorem six (s : Fin 6) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by
  revert s
  decide +kernel
theorem three (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by
  revert s
  decide +kernel

theorem centre_inj : Function.Injective centre := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [centre,Pos.fine,Prod.mk.injEq,Pos.mk.injEq] at *
  omega

theorem card_centres (C : Finset Pos) : (centres C).card = C.card :=
  card_image_of_injective _ centre_inj

theorem mono (C : Finset Pos) : ∀ z ∈ centres C, (z.1 : ZMod 3) - (z.2 : ZMod 3) = 0 := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  simp only [centre,Pos.fine,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  rw [show (2 : ZMod 3) = -1 by decide]
  ring
set_option maxHeartbeats 3000000 in
theorem ring_inj {z w : Pos} {s t : Fin 6} :
    ring z s = ring w t ↔ z = w ∧ s = t := by
  refine ⟨fun h => ?_,fun ⟨a,b⟩ => by rw [a,b]⟩
  rcases six s with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases six t with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [ring,Variational.diag,east,north,centre,Pos.fine,eastStep,northStep,Prod.ext_iff] at h
  all_goals constructor <;> first | rfl | apply centre_inj; simp [centre,Pos.fine,Prod.ext_iff]; omega | omega

theorem bridge_inj {z w : Pos} {s t : Fin 3} :
    bridge z s = bridge w t ↔ z = w ∧ s = t := by
  refine ⟨fun h => ?_,fun ⟨a,b⟩ => by rw [a,b]⟩
  rcases three s with rfl|rfl|rfl <;> rcases three t with rfl|rfl|rfl <;>
    simp [bridge,Variational.diag,east,north] at h
  all_goals exact ⟨centre_inj h,rfl⟩

set_option maxHeartbeats 1200000 in
theorem ring_ne_bridge (z w : Pos) (s : Fin 6) (t : Fin 3) : ring z s ≠ bridge w t := by
  rcases six s with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases three t with rfl|rfl|rfl <;>
    simp [ring,bridge,Variational.diag,east,north,centre,Pos.fine,eastStep,northStep,Prod.ext_iff]
  all_goals omega

set_option maxHeartbeats 3000000 in
theorem face_inj {z w : Pos} {s t : Fin 6} :
    face z s = face w t ↔ z = w ∧ s = t := by
  refine ⟨fun h => ?_,fun ⟨a,b⟩ => by rw [a,b]⟩
  rcases six s with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases six t with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [face,centre,Pos.fine,eastStep,northStep,Prod.ext_iff] at h
  all_goals constructor <;> first | rfl | apply centre_inj; simp [centre,Pos.fine,Prod.ext_iff]; omega | omega
end Kagome.Endpoint.RingGeometry

