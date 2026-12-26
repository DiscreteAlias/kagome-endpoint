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

open scoped ComplexConjugate

/-- Expectation of the occupation projector without normalizing the wave. -/
def occ (S : Finset (Spins Plane)) (p : PatchState) (i : Spins Plane) :=
  (localBra S (number i p) (number i p)).re

theorem occ_apply (S : Finset (Spins Plane)) (p : PatchState) (i : Spins Plane) :
    occ S p i = ∑ w ∈ S.powerset, if i ∈ w then (conj (p w) * p w).re else 0 := by
  rw [occ,localBra,Complex.re_sum]
  apply sum_congr rfl
  intro w _
  by_cases hi : i ∈ w <;> simp [number_apply,hi]

theorem occ_off {S : Finset (Spins Plane)} {i : Spins Plane} (p : PatchState) (h : i ∉ S) :
    occ S p i = 0 := by
  rw [occ_apply]
  apply sum_eq_zero
  intro w hw
  exact if_neg (fun hi => h (mem_powerset.mp hw hi))

theorem sum_occ (S : Finset (Spins Plane)) {p : PatchState} {k : ℕ} (h : Sector k p) :
    ∑ i ∈ S, occ S p i = k * weightD S p := by
  simp only [occ_apply]
  rw [sum_comm,weightD,localBra,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [← sum_filter,show S.filter (fun i => i ∈ w) = w by
      ext i; rw [mem_filter]; exact and_iff_right_of_imp (fun hi => mem_powerset.mp hw hi),
      sum_const,nsmul_eq_mul]
  by_cases he : w.card = k
  · rw [he]
  · simp [h w he]

def sites (f : Cells Plane) : Finset (Spins Plane) :=
  {first northStep f,second eastStep f,third f}

theorem mem_sites (f : Cells Plane) (i : Spins Plane) :
    i ∈ sites f ↔ f = (up i,false) ∨ f = (down eastStep northStep i,true) := by
  rw [← incidents]
  simp only [sites,mem_insert,mem_singleton]
  rfl

theorem incidence (S : Finset (Spins Plane)) (i : Spins Plane) (hi : i ∈ S) :
    (faces S).filter (fun f => i ∈ sites f) =
      {(up i,false),(down eastStep northStep i,true)} := by
  ext f
  simp only [mem_filter,mem_sites,mem_insert,mem_singleton]
  apply and_iff_right_of_imp
  intro h
  exact mem_biUnion.mpr ⟨i,hi,by simpa only [mem_insert,mem_singleton] using h⟩

theorem twice_sector (S : Finset (Spins Plane)) {p : PatchState} {k : ℕ} (h : Sector k p) :
    ∑ f ∈ faces S, ∑ i ∈ sites f, occ S p i = 2 * (k * weightD S p) := by
  calc
    _ = ∑ f ∈ faces S, ∑ i ∈ S, if i ∈ sites f then occ S p i else 0 := by
      apply sum_congr rfl
      intro f _
      rw [← sum_filter]
      symm
      refine sum_subset (fun i hi => (mem_filter.mp hi).2) ?_
      intro i hi hn
      exact occ_off p (fun hS => hn (mem_filter.mpr ⟨hS,hi⟩))
    _ = _ := by
      rw [sum_comm,← sum_occ S h,mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter,incidence S i hi,sum_pair (by simp),two_mul]

theorem bond_comm (S : Finset (Spins Plane)) (p : PatchState) (Δ : ℝ) (i j : Spins Plane) :
    localBond S p Δ i j = localBond S p Δ j i := by
  have h : localBra S (number i p) (number j p) = localBra S (number j p) (number i p) := by
    apply sum_congr rfl
    intro w _
    by_cases hi : i ∈ w <;> by_cases hj : j ∈ w <;> simp [number_apply,hi,hj]
  rw [localBond,localBond,h,add_comm (localBra _ (raise j p) _)]

def localCost (S : Finset (Spins Plane)) (p : PatchState) (Δ : ℝ) (i j k : Spins Plane) : ℝ :=
  occ S p i + occ S p j + occ S p k +
  2 * (localBond S p Δ i j + localBond S p Δ j k + localBond S p Δ k i)

theorem cost_rotate (S : Finset (Spins Plane)) (p : PatchState) (Δ : ℝ) (i j k : Spins Plane) :
    localCost S p Δ i j k = localCost S p Δ k i j := by
  unfold localCost
  ring

theorem cost_swap (S : Finset (Spins Plane)) (p : PatchState) (Δ : ℝ) (i j k : Spins Plane) :
    localCost S p Δ i j k = localCost S p Δ j i k := by
  rw [localCost,localCost,bond_comm S p Δ i j,bond_comm S p Δ j k,bond_comm S p Δ k i]
  ring

theorem face_cost (S : Finset (Spins Plane)) (p : PatchState) (Δ : ℝ) (f : Cells Plane) :
    localCost S p Δ (first northStep f) (second eastStep f) (third f) =
      (∑ i ∈ sites f, occ S p i) + 2 * value S p Δ f := by
  obtain ⟨hij,hjk,hki⟩ := Plateau.all_different eastStep northStep f
  rw [localCost,sites,sum_insert (by simp [hij,Ne.symm hki]),sum_pair hjk,value]
  ring

theorem cost_faces (C : Finset Plane) (S : Finset (Spins Plane)) (p : PatchState) (Δ : ℝ)
    (h : Sector (C.card+1) p) :
    2 * unscaled C S p Δ =
      ∑ f ∈ faces S, localCost S p Δ (first northStep f) (second eastStep f) (third f) := by
  simp only [face_cost,sum_add_distrib,twice_sector S h,← mul_sum,unscaled,mul_add]
end Kagome.Endpoint.RingGeometry

