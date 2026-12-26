import Kagome.Endpoint.OpeningWinners
import Kagome.Endpoint.Opening
import Kagome.Endpoint.LocalSpin

/-!
# Conditional tests for two-colour ambiguity

If every occupied spin in an up triangle has the same prescribed pair
of endpoint colours, at most one of its three sides is allowed. On that
subspace the incidence square measures exactly the mass with a hit.
Earlier tests use disjoint up triangles and hence commute with this row.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.OpeningTests
open Spin Finset LocalSpin
open Variational (Sq ex ey Plane point reducePoint)
open Color (Paint Hue EdgeType horizontal vertical diagonal)
open Projection.Periodic (up Site)
open scoped Classical

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {u v : T}
    {p : Paint u v} {a d : Hue}

abbrev Event (T : Type) := Finset (Site T) → Prop

def keep (G : Event T) (φ : State (Site T)) : State (Site T) :=
  fun w => if G w then φ w else 0

def costAt (x : T) (φ : State (Site T)) :=
  mass (Q (horizontal x) (diagonal x) (vertical x) φ)

def hit (x : T) (w : Finset (Site T)) : Prop := ∃ e ∈ w, up e = x

omit [AddCommGroup T] [DecidableEq T] in
theorem keep_le (G : Event T) (φ : State (Site T)) : mass (keep G φ) ≤ mass φ := by
  apply sum_le_sum
  intro w _
  by_cases h : G w
  · simp [keep,h]
  · simpa [keep,h] using Complex.normSq_nonneg (φ w)

omit [AddCommGroup T] [DecidableEq T] in
theorem split_keep (G Y : Event T) (φ : State (Site T)) :
    mass (keep (fun w => G w ∧ Y w) φ) + mass (keep (fun w => ¬ G w ∧ Y w) φ) =
      mass (keep Y φ) := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases h : G w <;> simp [keep,h]

theorem cost_hit (x : T) (φ : State (Site T)) (ne : a ≠ d)
    (allowed : ∀ w, φ w ≠ 0 → ∀ e ∈ w, up e = x → EdgeType p e a d) :
    mass (keep (hit x) φ) ≤ costAt x φ := by
  by_cases h : ∃ i, up i = x ∧ EdgeType p i a d
  · obtain ⟨i,hi,ht⟩ := h
    have unique : ∀ w, φ w ≠ 0 → ∀ e ∈ w, up e = x → e = i :=
      fun w hw e he hx => Color.forced_side ne hx hi (allowed w hw e he hx) ht
    have eq : keep (hit x) φ = number i φ := by
      funext w
      by_cases hw : φ w = 0
      · simp [keep,number_apply,hw]
      have iff : hit x w ↔ i ∈ w := by
        constructor
        · rintro ⟨e,he,hx⟩
          exact unique w hw e he hx ▸ he
        · exact fun he => ⟨i,he,hi⟩
      simp [keep,number_apply,iff]
    have off (e : Site T) (hx : up e = x) (he : e ≠ i) : raise e φ = 0 := by
      funext w
      rw [raise_apply]
      split
      · rfl
      exact by_contra fun hn => he (unique _ hn e (mem_insert_self _ _) hx)
    rw [eq,← raise_mass,costAt,Q,LinearMap.add_apply,LinearMap.add_apply]
    rcases (Color.anchored x i).mp hi with rfl|rfl|rfl
    · rw [off (diagonal x) rfl (by simp [horizontal,diagonal]),
        off (vertical x) rfl (by simp [horizontal,vertical]),add_zero,add_zero]
    · rw [off (horizontal x) rfl (by simp [horizontal,vertical]),
        off (diagonal x) rfl (by simp [vertical,diagonal]),zero_add,zero_add]
    · rw [off (horizontal x) rfl (by simp [horizontal,diagonal]),
        off (vertical x) rfl (by simp [vertical,diagonal]),zero_add,add_zero]
  · have hz : keep (hit x) φ = 0 := by
      funext w
      unfold keep
      split
      · rename_i ha
        obtain ⟨i,hi,hx⟩ := ha
        exact by_contra fun hn => h ⟨i,hx,allowed _ hn _ hi hx⟩
      · rfl
    rw [hz,(mass_zero _).mpr rfl]
    exact mass_nonneg _

def Outside (Y : Event T) (x : T) := ∀ w i, up i = x → (Y (insert i w) ↔ Y w)

omit [AddCommGroup T] in
theorem cost_exterior (x : T) (φ : State (Site T)) {Y : Event T} (h : Outside Y x) :
    costAt x (keep Y φ) ≤ costAt x φ := by
  have eq : Q (horizontal x) (diagonal x) (vertical x) (keep Y φ) =
      keep Y (Q (horizontal x) (diagonal x) (vertical x) φ) := by
    funext w
    simp only [Q,LinearMap.add_apply,Pi.add_apply,raise_apply,keep,
      h w (horizontal x) rfl,h w (diagonal x) rfl,h w (vertical x) rfl]
    by_cases hy : Y w <;> simp [hy]
  rw [costAt,eq]
  exact keep_le _ _

omit [AddCommGroup T] in
theorem test_row (x : T) (φ : State (Site T)) {Y G : Event T} (h : Outside Y x) :
    costAt x (keep (fun w => G w ∧ Y w) φ) ≤
      2 * costAt x φ + 18 * mass (keep (fun w => ¬ G w ∧ Y w) φ) := by
  let r := keep (fun w => ¬ G w ∧ Y w) φ
  have eq : keep (fun w => G w ∧ Y w) φ = keep Y φ - r := by
    funext w
    by_cases hg : G w <;> simp [r,keep,hg]
  have two (u v : State (Site T)) : mass (u-v) ≤ 2 * mass u + 2 * mass v := by
    simp only [mass,mul_sum,← sum_add_distrib,Pi.sub_apply,Complex.normSq_eq_norm_sq]
    apply sum_le_sum
    intro w _
    nlinarith [sq_nonneg (‖u w‖ - ‖v w‖),
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u w) (v w)) 2]
  rw [eq,costAt,map_sub]
  apply (two _ _).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (cost_exterior x φ h) (by norm_num))
    (by rw [show (18:ℝ) = 2*9 by norm_num,mul_assoc]
        exact mul_le_mul_of_nonneg_left (Q_le _ _ _ r) (by norm_num))

/-- One of nine up triangles has a hit. Every spin in all nine triangles
is required to join the same two colours. -/
def TestAt (p : Paint u v) (a d : Hue) (f : (Fin 3 × Fin 3) → T) (w : Finset (Site T)) : Prop :=
  (∃ r, hit (f r) w) ∧ (∀ r, ∀ e ∈ w, up e = f r → EdgeType p e a d)

omit [Fintype T] in
theorem test_outside (p : Paint u v) (a d : Hue) (f : (Fin 3 × Fin 3) → T)
    {x : T} (ne : ∀ r, x ≠ f r) : Outside (TestAt p a d f) x := by
  intro w i hi
  constructor
  · rintro ⟨⟨r,e,he,hu⟩,h⟩
    have hne : e ≠ i := fun eq => ne r (hi.symm.trans (eq ▸ hu))
    exact ⟨⟨r,e,(mem_insert.mp he).resolve_left hne,hu⟩,
      fun t j hj => h t j (mem_insert_of_mem hj)⟩
  · rintro ⟨⟨r,e,he,hu⟩,h⟩
    refine ⟨⟨r,e,mem_insert_of_mem he,hu⟩,?_⟩
    intro t j hj heq
    have hne : j ≠ i := fun eq => ne t (hi.symm.trans (eq ▸ heq))
    exact h t j ((mem_insert.mp hj).resolve_left hne) heq

omit [AddCommGroup T] [DecidableEq T] in
theorem mass_hits (f : (Fin 3 × Fin 3) → T) (φ : State (Site T))
    (hits : ∀ w, φ w ≠ 0 → ∃ r, hit (f r) w) :
    mass φ ≤ ∑ r, mass (keep (hit (f r)) φ) := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  by_cases hw : φ w = 0
  · rw [hw,map_zero]
    exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
  obtain ⟨r,hr⟩ := hits w hw
  apply le_trans _ (single_le_sum (fun _ _ => Complex.normSq_nonneg _) (mem_univ r))
  simp [keep,hr]

/-- The contraction uses no independence hypothesis about the measured
occupations. The exterior event is allowed to depend on every other spin. -/
theorem contract (p : Paint u v) (ne : a ≠ d) (f : (Fin 3 × Fin 3) → T)
    (φ : State (Site T)) {Y : Event T} (out : ∀ r, Outside Y (f r)) :
    163 * mass (keep (fun w => TestAt p a d f w ∧ Y w) φ) ≤
      162 * mass (keep Y φ) + 2 * ∑ r, costAt (f r) φ := by
  let G := TestAt p a d f
  let ψ := keep (fun w => G w ∧ Y w) φ
  have good (w) (hw : ψ w ≠ 0) : TestAt p a d f w := by
    by_contra hn
    exact hw (if_neg (fun h => hn h.1))
  have h : mass ψ ≤ ∑ r, (2 * costAt (f r) φ +
      18 * mass (keep (fun w => ¬ G w ∧ Y w) φ)) := by
    apply (mass_hits f ψ (fun w hw => (good w hw).1)).trans
    apply sum_le_sum
    intro r _
    exact (cost_hit (f r) ψ ne (p := p) (fun w hw => (good w hw).2 r)).trans
      (test_row (f r) φ (out r))
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_prod,
      Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  change 163 * mass ψ ≤ _
  linarith only [h,split_keep G Y φ]

def before (p : Paint u v) (a d : Hue) (f : ℕ → (Fin 3 × Fin 3) → T) : ℕ → Event T
  | 0 => fun _ => True
  | n + 1 => fun w => TestAt p a d (f n) w ∧ before p a d f n w

omit [Fintype T] [DecidableEq T] in
theorem before_of_pass (p : Paint u v) (a d : Hue) (f : ℕ → (Fin 3 × Fin 3) → T)
    {n : ℕ} (w : Finset (Site T)) (h : ∀ k < n, TestAt p a d (f k) w) :
    before p a d f n w := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h n (by omega),ih (fun k hk => h k (by omega))⟩

omit [Fintype T] in
theorem before_outside (p : Paint u v) (a d : Hue) (f : ℕ → (Fin 3 × Fin 3) → T)
    {x : T} {n : ℕ} (off : ∀ k < n, ∀ r, x ≠ f k r) :
    Outside (before p a d f n) x := by
  induction n with
  | zero => exact fun _ _ _ => Iff.rfl
  | succ n ih =>
    intro w i hi
    exact and_congr (test_outside p a d (f n) (off n (by omega)) w i hi)
      (ih (fun k hk => off k (by omega)) w i hi)

theorem before_step (p : Paint u v) (ne : a ≠ d) (f : ℕ → (Fin 3 × Fin 3) → T)
    (φ : State (Site T)) {n : ℕ} (off : ∀ k < n, ∀ r t, f n r ≠ f k t) :
    163 * mass (keep (before p a d f (n+1)) φ) ≤
      162 * mass (keep (before p a d f n) φ) + 2 * ∑ r, costAt (f n r) φ :=
  contract p ne (f n) φ (fun r => before_outside p a d f (fun k hk => off k hk r))

end Kagome.Endpoint.OpeningTests
