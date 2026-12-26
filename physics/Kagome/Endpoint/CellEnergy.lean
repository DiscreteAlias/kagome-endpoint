import Kagome.Endpoint.CellEnergyTrace

/-!
An entangled state on separated supports can be replaced by a product
of exact-number cell states without increasing cost. Sample a configuration
with its squared-amplitude weight. Keep two conditional states, with
complementary exteriors fixed by this *same* configuration. Their particle
numbers add correctly at each sample. The sum of normalized costs has
expectation exactly the input cost. Choose a sample at or below the mean
and repeat on the remaining cells.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.CellEnergy
open Spin Variational Finset
open Plateau (Spins)
variable {T ι : Type} [AddCommGroup T] [DecidableEq T] [Fintype T]
  {u v : T} {X Y : Finset (Spins T)} {p : State (Spins T)} {k : ℕ}

def quotient (u v : T) (Δ : ℝ) (p : State (Spins T)) : ℝ :=
  cost u v Δ (1+2*Δ) p / mass p

theorem mass_quotient (u v : T) (Δ : ℝ) (p : State (Spins T)) :
    mass p * quotient u v Δ p = cost u v Δ (1+2*Δ) p := by
  by_cases z : p = 0
  · subst p
    simp [quotient,cost,Plateau.form]
  exact mul_div_cancel₀ _ (mt (mass_zero _).mp z)

theorem average (d : Apart u v X Y) (hp : On (X ∪ Y) p) (Δ : ℝ) :
    (∑ w ∈ (X ∪ Y).powerset, Complex.normSq (p w) *
      (quotient u v Δ (slice X p (w \ X)) + quotient u v Δ (slice Y p (w \ Y)))) =
    cost u v Δ (1+2*Δ) p := by
  simp only [mul_add,sum_add_distrib]
  rw [weighted d.disjoint p (quotient u v Δ),
      show (∑ w ∈ (X ∪ Y).powerset, Complex.normSq (p w) *
          quotient u v Δ (slice Y p (w \ Y))) =
          ∑ s ∈ X.powerset, mass (slice Y p s) * quotient u v Δ (slice Y p s) by
        rw [union_comm]
        exact weighted d.disjoint.symm _ _]
  simp only [mass_quotient]
  exact (trace_identity d hp _ _).symm

omit [AddCommGroup T] [DecidableEq T] in
theorem below_mean (hp : On X p) (hn : mass p = 1) (F : Finset (Spins T) → ℝ) :
    ∃ w, p w ≠ 0 ∧ F w ≤ ∑ s ∈ X.powerset, Complex.normSq (p s) * F s := by
  let e := ∑ s ∈ X.powerset, Complex.normSq (p s) * F s
  have prob : (∑ s ∈ X.powerset, Complex.normSq (p s)) = 1 := (mass_on hp).symm.trans hn
  have nz : (∑ s ∈ X.powerset, Complex.normSq (p s)) ≠ 0 := by rw [prob]; exact one_ne_zero
  obtain ⟨w,hw,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
  by_contra! fail
  have lt (s) (hs : Complex.normSq (p s) ≠ 0) :
      Complex.normSq (p s) * e < Complex.normSq (p s) * F s :=
    mul_lt_mul_of_pos_left (fail s (mt Complex.normSq_eq_zero.mpr hs))
      (lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hs))
  have bad : (∑ s ∈ X.powerset, Complex.normSq (p s)) * e < e := by
    rw [sum_mul]
    refine sum_lt_sum (fun s _ => ?_) ⟨w,hw,lt w ne⟩
    by_cases h : Complex.normSq (p s) = 0
    · simp [h]
    exact (lt s h).le
  rw [prob,one_mul] at bad
  exact (lt_irrefl _ bad)

theorem split_pair (Δ : ℝ) (d : Apart u v X Y)
    (hp : On (X ∪ Y) p) (hn : mass p = 1) (sec : Sector k p) :
    ∃ a b x y, a + b = k ∧ x + y ≤ cost u v Δ (1+2*Δ) p ∧
      Attains u v Δ X a x ∧ Attains u v Δ Y b y := by
  obtain ⟨w,hw,cheap⟩ := below_mean hp hn fun w =>
    quotient u v Δ (slice X p (w \ X)) + quotient u v Δ (slice Y p (w \ Y))
  refine ⟨(w ∩ X).card,(w ∩ Y).card,_,_,?_,cheap.trans_eq (average d hp Δ),
          normalize _ _ _ (slice_on _ _ _) (slice_sector sec w X hw) (slice_ne w X hw),
          normalize _ _ _ (slice_on _ _ _) (slice_sector sec w Y hw) (slice_ne w Y hw)⟩
  rw [← disjoint_partition d.disjoint (hp w hw),card_inter_add_card_sdiff]
  exact by_contra fun h => hw (sec w h)

theorem no_sites (u v : T) (Δ : ℝ)
    (hp : On ∅ p) (hn : mass p = 1) (sec : Sector k p) :
    0 = k ∧ 0 ≤ cost u v Δ (1+2*Δ) p := by
  obtain ⟨w,hw,_⟩ := below_mean hp hn (fun _ => 0)
  obtain rfl := subset_empty.mp (hp w hw)
  have d : Apart u v ∅ ∅ := fun _ _ _ _ _ m => (notMem_empty _ m).elim
  have z : slice ∅ p ∅ = p := by
    funext w
    by_cases h : w ⊆ ∅
    · rw [slice_eq _ _ h,union_empty]
    rw [slice,if_neg h]
    exact Eq.symm (by_contra fun g => h (hp w g))
  have e := trace_identity d (show On (∅ ∪ ∅) p by simpa using hp) Δ (1+2*Δ)
  simp only [powerset_empty,sum_singleton,z] at e
  exact ⟨by_contra fun h => hw (sec _ h),by linarith⟩

/-- Arbitrary finite clusters and a general normalized state in an exact
sector. The output occupations and energies are simultaneously attainable
on the individual supports. No anisotropy bound is required here. -/
theorem split {I : Finset ι} {U : ι → Finset (Spins T)} (Δ : ℝ)
    (apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Apart u v (U i) (U j))
    (onU : On (I.biUnion U) p) (norm : mass p = 1) (sec : Sector k p) :
    ∃ (n : ι → ℕ) (e : ι → ℝ), (∑ i ∈ I, n i) = k ∧
      (∑ i ∈ I, e i) ≤ cost u v Δ (1+2*Δ) p ∧ ∀ i ∈ I, Attains u v Δ (U i) (n i) (e i) := by
  classical
  induction I using Finset.induction_on generalizing p k with
  | empty =>
    rw [biUnion_empty] at onU
    obtain ⟨num,low⟩ := no_sites u v Δ onU norm sec
    exact ⟨fun _ => 0,fun _ => 0,by simpa using num,by simpa using low,by simp⟩
  | @insert i I out ih =>
    have here := mem_insert_self i I
    have sub := subset_insert i I
    have d : Apart u v (U i) (I.biUnion U) := by
      apply Apart.union
      intro j hj
      exact apart i here j (sub hj) (fun eq => out (eq ▸ hj))
    rw [biUnion_insert] at onU
    obtain ⟨a,b,x,y,num,low,first,q,hq,nq,sq,eq⟩ := split_pair Δ d onU norm sec
    obtain ⟨n,e,tailN,tailE,tail⟩ :=
      ih (fun j hj l hl => apart j (sub hj) l (sub hl)) hq nq sq
    rw [eq] at tailE
    let N := Function.update n i a
    let E := Function.update e i x
    have ne (j) (hj : j ∈ I) : j ≠ i := fun h => out (h ▸ hj)
    have nt (j) (hj : j ∈ I) : N j = n j := Function.update_of_ne (ne j hj) _ _
    have et (j) (hj : j ∈ I) : E j = e j := Function.update_of_ne (ne j hj) _ _
    refine ⟨N,E,?_,?_,?_⟩
    · rw [sum_insert out,sum_congr rfl nt,tailN]
      simpa [N] using num
    · rw [sum_insert out,sum_congr rfl et,show E i = x by simp [E]]
      exact (add_le_add (le_refl x) tailE).trans low
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [N,E] using first
      · rw [nt _ hj,et _ hj]
        exact tail j hj

end Kagome.Endpoint.CellEnergy
