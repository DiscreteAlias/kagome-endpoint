import Kagome.Endpoint.CellEnergySlice

/-! Decomposition of the actual XXZ quadratic form into conditional forms
for two supports meeting disjoint sets of triangles. The operator may
move spins to sites outside both supports. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.CellEnergy
open Spin Variational Finset Projection.Periodic
open Plateau (Spins Cells first second third form form_add form_sum form_smul)
variable {E : Type} [DecidableEq E] [Fintype E] {S T : Finset E} {p : State E}

def Resolves (S T : Finset E) (p : State E) (A : Op E) : Prop :=
  form A p = (∑ t ∈ T.powerset, form A (slice S p t)) +
    ∑ s ∈ S.powerset, form A (slice T p s)

theorem Resolves.swap {A : Op E} (h : Resolves S T p A) : Resolves T S p A :=
  h.trans (add_comm _ _)

theorem Resolves.add {A B : Op E} (a : Resolves S T p A) (b : Resolves S T p B) :
    Resolves S T p (A+B) := by
  unfold Resolves at *
  simp only [form_add,a,b,sum_add_distrib]
  ring

theorem Resolves.scale {A : Op E} (a : Resolves S T p A) (r : ℝ) :
    Resolves S T p ((r:ℂ) • A) := by
  unfold Resolves at *
  simp only [form_smul,a,← mul_sum,mul_add]

theorem Resolves.sum {I : Type} [Fintype I] {A : I → Op E} (a : ∀ i, Resolves S T p (A i)) :
    Resolves S T p (∑ i, A i) := by
  unfold Resolves at *
  simp only [form_sum,a,sum_add_distrib]
  rw [sum_comm (s := univ) (t := T.powerset),sum_comm (s := univ) (t := S.powerset)]

theorem of_off {A : Op E} (h : bra p (A p) =
    ∑ t ∈ T.powerset, bra (slice S p t) (A (slice S p t)))
    (z : ∀ s, bra (slice T p s) (A (slice T p s)) = 0) :
    Resolves S T p A := by
  have zero : ∀ s, form A (slice T p s) = 0 :=
    fun s => congrArg Complex.re (z s)
  have e := congrArg Complex.re h
  rw [Complex.re_sum] at e
  rw [Resolves,sum_eq_zero (fun s _ => zero s),add_zero]
  exact e

theorem number_off (d : Disjoint S T) (hp : On (S ∪ T) p) {i : E} (hi : i ∉ T) :
    Resolves S T p (number i) := by
  apply of_off
  · rw [slice_bra d hp]
    apply sum_congr rfl
    intro t ht
    rw [slice_number _ _ (fun m => hi (mem_powerset.mp ht m))]
  · intro s
    rw [((slice_on T p s).frozen hi).number_zero,map_zero]

theorem number_resolves (d : Disjoint S T) (hp : On (S ∪ T) p) (i : E) :
    Resolves S T p (number i) := by
  by_cases hi : i ∈ S
  · exact number_off d hp (disjoint_left.mp d hi)
  exact (number_off d.symm (by rwa [union_comm]) hi).swap

theorem interaction_off (d : Disjoint S T) (hp : On (S ∪ T) p) {i j : E}
    (hi : i ∉ T) (hj : j ∉ T) (ne : i ≠ j) (Δ : ℝ) :
    Resolves S T p (interaction Δ i j) := by
  apply of_off
  · rw [interaction_element ne,slice_bra d (hp.raise j),slice_bra d (hp.raise i),
        slice_bra d (hp.number i),← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    rw [slice_raise_off hp hj ht,slice_raise_off hp hi ht,
        slice_number _ _ (fun m => hi (mem_powerset.mp ht m)),
        slice_number _ _ (fun m => hj (mem_powerset.mp ht m)),interaction_element ne]
  · intro s
    exact ((slice_on T p s).frozen hi).interaction_zero ne Δ

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {u v : G}
    {X Y : Finset (Spins G)} {ψ : State (Spins G)}

theorem interaction_resolves (d : Apart u v X Y) (hp : On (X ∪ Y) ψ)
    {f : Cells G} {i j : Spins G}
    (hi : (torus u v).onFace f i) (hj : (torus u v).onFace f j) (ne : i ≠ j) (Δ : ℝ) :
    Resolves X Y ψ (interaction Δ i j) := by
  rcases d.pair hi hj with ⟨a,b⟩ | ⟨a,b⟩
  · exact (interaction_off d.disjoint.symm (by rwa [union_comm]) a b ne Δ).swap
  · exact interaction_off d.disjoint hp a b ne Δ

theorem trace_identity (d : Apart u v X Y) (hp : On (X ∪ Y) ψ) (Δ h : ℝ) :
    cost u v Δ h ψ = (∑ t ∈ Y.powerset, cost u v Δ h (slice X ψ t)) +
                       ∑ s ∈ X.powerset, cost u v Δ h (slice Y ψ s) := by
  change Resolves X Y ψ (Variational.relative u v Δ h)
  unfold Variational.relative periodicSum flips
  apply Resolves.add
  · apply Resolves.sum
    intro f
    have m : (torus u v).onFace f (first v f) := .inl rfl
    have n : (torus u v).onFace f (second u f) := .inr (.inl rfl)
    have l : (torus u v).onFace f (third f) := .inr (.inr rfl)
    obtain ⟨ij,jk,ki⟩ := Plateau.all_different u v f
    exact ((interaction_resolves d hp m n ij Δ).add
      (interaction_resolves d hp n l jk Δ)).add (interaction_resolves d hp l m ki Δ)
  · exact (Resolves.sum (A:=number) (number_resolves d.disjoint hp)).scale _

end Kagome.Endpoint.CellEnergy
