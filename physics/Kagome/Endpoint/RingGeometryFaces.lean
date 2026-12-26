import Kagome.Endpoint.RingGeometry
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

def front (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩
def back (i : Fin 3) : Fin 6 := ⟨i.val+3, by omega⟩

theorem key_front (z : Pos) (i : Fin 3) : key z (front i) = (z, i) := by
  rcases three i with rfl|rfl|rfl <;> rfl

theorem key_back (z : Pos) (i : Fin 3) :
    key (z.plus (step i)) (back i) = (z, i) := by
  rcases three i with rfl|rfl|rfl <;>
    simp [key,back,Pos.plus,Pos.minus,step]

theorem ring_faces (z : Pos) (s : Fin 6) (f : Cells Plane) :
    (torus eastStep northStep).onFace f (ring z s) ↔
      f = face z s ∨ f = face z (prev s) := by
  rw [incidents]
  rcases six s with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [ring,face,prev,east,north,Variational.diag,up,down,sub_right_comm,or_comm]

theorem bridge_faces (z : Pos) (s : Fin 3) (f : Cells Plane) :
    (torus eastStep northStep).onFace f (bridge z s) ↔
      f = face z (front s) ∨ f = face (z.plus (step s)) (back s) := by
  rw [incidents]
  rcases f with ⟨⟨x,y⟩,t⟩
  cases t <;> rcases three s with rfl|rfl|rfl <;>
    simp [bridge,face,front,back,east,north,Variational.diag,up,down,Pos.plus,step,
      centre,Pos.fine,eastStep,northStep,Prod.ext_iff] <;> omega

theorem corner (z : Pos) (s : Fin 6) : Corner eastStep northStep (face z s) (centre z) := by
  rcases six s with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Corner,face,eastStep,northStep,Prod.ext_iff]

variable {C : Finset Pos} {B : Finset (Pos × Fin 3)}

theorem mem_ring {z : Pos} (s : Fin 6) :
    ring z s ∈ support C B ↔ z ∈ C := by
  constructor
  · intro h
    rcases mem_union.mp h with hr|hb
    · obtain ⟨⟨w,t⟩,hc,eq⟩ := mem_image.mp hr
      rw [← (ring_inj.mp eq).1]
      exact (mem_product.mp hc).1
    · obtain ⟨⟨w,t⟩,_,eq⟩ := mem_image.mp hb
      exact (ring_ne_bridge z w s t eq.symm).elim
  · intro h
    exact mem_union_left _ (mem_image.mpr ⟨(z,s),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩)

theorem mem_bridge {z : Pos} {i : Fin 3} :
    bridge z i ∈ support C B ↔ (z,i) ∈ B := by
  constructor
  · intro h
    rcases mem_union.mp h with hr|hb
    · obtain ⟨⟨w,t⟩,_,eq⟩ := mem_image.mp hr
      exact (ring_ne_bridge w z t i eq).elim
    · obtain ⟨⟨w,t⟩,hc,eq⟩ := mem_image.mp hb
      rw [← (bridge_inj.mp eq).1,← (bridge_inj.mp eq).2]
      exact hc
  · intro h
    exact mem_union_right _ (mem_image.mpr ⟨(z,i),h,rfl⟩)

theorem incident (h : Internal C B) {j : Spins Plane} (hj : j ∈ support C B)
    (f : Cells Plane) (hf : (torus eastStep northStep).onFace f j) :
    ∃ z ∈ C, ∃ s, face z s = f := by
  rcases mem_union.mp hj with hr|hb
  · obtain ⟨⟨z,s⟩,hc,rfl⟩ := mem_image.mp hr
    rcases (ring_faces z s f).mp hf with rfl|rfl
    · exact ⟨z,(mem_product.mp hc).1,s,rfl⟩
    · exact ⟨z,(mem_product.mp hc).1,prev s,rfl⟩
  · obtain ⟨⟨z,i⟩,hc,rfl⟩ := mem_image.mp hb
    rcases (bridge_faces z i f).mp hf with rfl|rfl
    · exact ⟨z,(h _ hc).1,front i,rfl⟩
    · exact ⟨_,(h _ hc).2,back i,rfl⟩

theorem cover (h : Internal C B) :
    Covers eastStep northStep (centres C) (support C B) := by
  intro j hj f hf
  obtain ⟨z,hz,s,rfl⟩ := incident h hj f hf
  exact ⟨_,mem_image_of_mem _ hz,corner z s⟩

theorem faces_eq (h : Internal C B) :
    faces (support C B) = (C ×ˢ univ).image (fun x => face x.1 x.2) := by
  ext f
  constructor
  · intro hf
    obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hf
    have he := (incidents eastStep northStep j f).mpr
      (by simpa only [mem_insert,mem_singleton] using hf)
    obtain ⟨z,hz,s,rfl⟩ := incident h hj f he
    exact mem_image.mpr ⟨(z,s),mem_product.mpr ⟨hz,mem_univ _⟩,rfl⟩
  · intro hf
    obtain ⟨⟨z,s⟩,hs,rfl⟩ := mem_image.mp hf
    refine mem_biUnion.mpr ⟨ring z s,(mem_ring s).mpr (mem_product.mp hs).1,?_⟩
    simp only [mem_insert,mem_singleton,← incidents,ring_faces,true_or]

theorem sum_faces {A : Type} [AddCommMonoid A] (h : Internal C B) (g : Cells Plane → A) :
    ∑ f ∈ faces (support C B), g f = ∑ z ∈ C, ∑ s : Fin 6, g (face z s) := by
  rw [faces_eq h,sum_image,sum_product]
  rintro ⟨z,s⟩ _ ⟨w,t⟩ _ eq
  exact Prod.ext (face_inj.mp eq).1 (face_inj.mp eq).2
end Kagome.Endpoint.RingGeometry

