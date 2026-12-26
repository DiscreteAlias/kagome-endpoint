import Kagome.Variational.Width
import Kagome.Fixed.Packing

/-!
# Stitching guarded cells into a physical crystal

All cell witnesses live on the target torus. They may have different
occupations, energies and supports. An arbitrary subset of the remaining
centres can be left vacant. Separation uses the two incident faces of each
spin, so the supports may share neighbouring spins outside their supports.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024

namespace Kagome.Endpoint.Stitch

open Spin Finset Variational
open Plateau (Spins Color3 cellsOf source target first second third trap signAt)
open Kagome.Fixed.Packing (Repacking holes cellCharge choose repackIn)

variable {T ι α : Type} [AddCommGroup T] [DecidableEq T] [Fintype T]
  {u v : T} {Δ ε : ℝ} {χ : T →+ Color3} {a : Color3}

/-- Guard centres, not raw spin disjointness, separate the summands. -/
structure Guarded (u v : T) (χ : T →+ Color3) (a : Color3) (I : Finset ι)
    (C : ι → Finset T) (U : ι → Finset (Spins T)) : Prop where
  mono : ∀ i ∈ I, ∀ x ∈ C i, χ x = a
  disjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j)
  cover : ∀ i ∈ I, Covers u v (C i) (U i)

variable {I : Finset ι} {C : ι → Finset T} {U : ι → Finset (Spins T)}
  {k : ι → ℕ} {E : ι → ℝ}

/-- The support records frozen sites of a full-torus state. Forgetting this
extra information changes neither the particle count nor the energy. -/
theorem on_univ {X : Finset (Spins T)} {j : ℕ} (h : Attains u v Δ X j ε) :
    Attains u v Δ univ j ε := by
  obtain ⟨p, _, hp, hs, he⟩ := h
  exact ⟨p, fun w _ => subset_univ w, hp, hs, he⟩

/-- The required sign of the cell energy follows for any physical witness
at or above the local positivity threshold. -/
theorem cost_nonnegative {X : Finset (Spins T)} {j : ℕ} (hΔ : -(1/2) ≤ Δ)
    (h : Attains u v Δ X j ε) : 0 ≤ ε := by
  obtain ⟨p, _, _, _, he⟩ := h
  exact he ▸ saturation_pos u v hΔ p

omit [Fintype T] in
theorem Guarded.union_cover (g : Guarded u v χ a I C U) :
    Covers u v (I.biUnion C) (I.biUnion U) := by
  intro j hj f hf
  obtain ⟨i, hi, hij⟩ := mem_biUnion.mp hj
  obtain ⟨x, hx, hfx⟩ := g.cover i hi j hij f hf
  exact ⟨x, mem_biUnion.mpr ⟨i, hi, hx⟩, hfx⟩

theorem Guarded.subset (g : Guarded u v χ a I C U) : I.biUnion C ⊆ cellsOf χ a := by
  intro x hx
  obtain ⟨i, hi, hix⟩ := mem_biUnion.mp hx
  exact mem_filter.mpr ⟨mem_univ _, g.mono i hi x hix⟩

omit [Fintype T] in
theorem Guarded.card (g : Guarded u v χ a I C U) :
    (I.biUnion C).card = ∑ i ∈ I, (C i).card :=
  card_biUnion (show I.toSet.PairwiseDisjoint C from g.disjoint)

/-- The cancellation argument of Variational.Rings with a general colour.
A face meeting no chosen ring has three empty sites. -/
theorem background_any (hu : χ u = 1) (hv : χ v = -1)
    {R : Finset T} (sub : R ⊆ cellsOf χ a) :
    Attains u v Δ (rings u v R) R.card 0 := by
  have nz : background u v R ≠ 0 :=
    Plateau.witness (· ∈ R) (source u v) (target u v) R (fun _ h => h) Sum.inl (fun _ => rfl)
  have w := normalize u v Δ (background_on u v R) (Plateau.product_pure _ _ _) nz
  have mono : ∀ x ∈ R, χ x = a := fun _ hx => (mem_filter.mp (sub hx)).2
  have cancel (f : Plateau.Cells T) :
      Plateau.TripleOK (background u v R) (first v f) (second u f) (third f) := by
    obtain ⟨ij, jk, ki⟩ := Plateau.cycle_eq u v f
    by_cases touched : source u v (first v f) ∈ R ∨ source u v (second u f) ∈ R ∨
        source u v (third f) ∈ R
    · apply Plateau.triangle_cancels R.card (· ∈ R) (source u v) (target u v) ij jk ki
      have h := Plateau.corner u v χ hu hv a f
      unfold Plateau.OneCorner at *
      grind
    · push Not at touched
      let L := trap (· ∈ R) (source u v) (target u v)
      let σ := signAt (· ∈ R) (source u v)
      have h₁ : L (first v f) = none := by simp [L, trap, ij, touched.1, touched.2.1]
      have h₂ : L (second u f) = none := by simp [L, trap, jk, touched.2.1, touched.2.2]
      have h₃ : L (third f) = none := by simp [L, trap, ki, touched.2.2, touched.1]
      refine ⟨fun w => ?_, fun _ h _ => Plateau.off_color L R.card σ h₁ h,
        fun _ h _ => Plateau.off_color L R.card σ h₂ h,
        fun _ h _ => Plateau.off_color L R.card σ h₃ h⟩
      change Plateau.eraseRow _ (Plateau.productState L R.card σ) w +
        Plateau.eraseRow _ (Plateau.productState L R.card σ) w +
        Plateau.eraseRow _ (Plateau.productState L R.card σ) w = 0
      rw [Plateau.off_row L _ σ h₁, Plateau.off_row L _ σ h₂, Plateau.off_row L _ σ h₃,
        add_zero, add_zero]
  rw [cost_zero Δ u v cancel, zero_div] at w
  exact w

/-- Construct a normalized product in the full subset basis. -/
theorem factors (hu : χ u = 1) (hv : χ v = -1) (g : Guarded u v χ a I C U)
    (one : ∀ i ∈ I, Attains u v Δ (U i) (k i) (E i)) :
    Attains u v Δ (I.biUnion U) (∑ i ∈ I, k i) (∑ i ∈ I, E i) := by
  classical
  let p := fun i => if h : i ∈ I then (one i h).choose else 0
  have spec (i) (hi : i ∈ I) : On (U i) (p i) ∧ mass (p i) = 1 ∧
      Sector (k i) (p i) ∧ cost u v Δ (1 + 2 * Δ) (p i) = E i := by
    rw [show p i = (one i hi).choose from dif_pos hi]
    exact (one i hi).choose_spec
  have apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Apart u v (U i) (U j) := by
    intro i hi j hj ne
    exact separate χ hu hv (g.cover i hi) (g.cover j hj) (g.disjoint i hi j hj ne)
      (fun x hx y hy => (g.mono i hi x hx).trans (g.mono j hj y hy).symm)
  obtain ⟨w, onW, unitW, sectorW, costW, _⟩ := assemble Δ (1 + 2 * Δ) I U p k apart
    (fun i h => (spec i h).1) (fun i h => (spec i h).2.1) (fun i h => (spec i h).2.2.1)
  exact ⟨w, onW, unitW, sectorW, costW.trans (sum_congr rfl (fun i h => (spec i h).2.2.2))⟩

/-- Fill any chosen set of unused rings, with zero additional cost. -/
theorem fill (hu : χ u = 1) (hv : χ v = -1) (g : Guarded u v χ a I C U)
    (one : ∀ i ∈ I, Attains u v Δ (U i) (k i) (E i))
    {R : Finset T} (hR : R ⊆ cellsOf χ a \ I.biUnion C) :
    Attains u v Δ (I.biUnion U ∪ rings u v R) ((∑ i ∈ I, k i) + R.card) (∑ i ∈ I, E i) := by
  have sub : R ⊆ cellsOf χ a := fun _ h => (mem_sdiff.mp (hR h)).1
  have dis : Disjoint (I.biUnion C) R :=
    disjoint_left.mpr fun _ h j => (mem_sdiff.mp (hR j)).2 h
  have apart := separate χ hu hv g.union_cover (rings_covers u v R) dis
    (fun _ hx _ hy => (mem_filter.mp (g.subset hx)).2.trans (mem_filter.mp (sub hy)).2.symm)
  simpa only [add_zero] using
    (factors hu hv g one).plus (background_any hu hv sub) apart

/-- Vacant centres are specified physically. Every spin on their rings is
outside the resulting support and is therefore frozen in the vacuum. -/
theorem with_holes (hu : χ u = 1) (hv : χ v = -1) (g : Guarded u v χ a I C U)
    (one : ∀ i ∈ I, Attains u v Δ (U i) (k i) (E i))
    {H : Finset T} (hH : H ⊆ cellsOf χ a \ I.biUnion C) :
    ∃ X, Attains u v Δ X
      ((∑ i ∈ I, k i) + (Fintype.card (Spins T) / 9 - (∑ i ∈ I, (C i).card) - H.card))
      (∑ i ∈ I, E i) ∧ Disjoint X (rings u v H) := by
  let S := cellsOf χ a \ I.biUnion C
  let R := S \ H
  have sub : R ⊆ S := sdiff_subset
  have hc : R.card = Fintype.card (Spins T) / 9 - (∑ i ∈ I, (C i).card) - H.card := by
    have h₁ : R.card + H.card = S.card := card_sdiff_add_card_eq_card hH
    have h₂ : S.card + (I.biUnion C).card = (cellsOf χ a).card := card_sdiff_add_card_eq_card g.subset
    have h₃ := Plateau.spin_count u χ hu a
    rw [g.card] at h₂
    omega
  have w := fill hu hv g one sub
  rw [hc] at w
  refine ⟨_, w, ?_⟩
  have hmono : ∀ y ∈ H, χ y = a :=
    fun _ hy => (mem_filter.mp (mem_sdiff.mp (hH hy)).1).2
  have d₁ : Disjoint (I.biUnion C) H :=
    disjoint_left.mpr fun _ h j => (mem_sdiff.mp (hH j)).2 h
  have d₂ : Disjoint R H := disjoint_left.mpr fun _ h j => (mem_sdiff.mp h).2 j
  apply disjoint_union_left.mpr
  exact ⟨(separate χ hu hv g.union_cover (rings_covers u v H) d₁
      (fun x hx y hy => (mem_filter.mp (g.subset hx)).2.trans (hmono y hy).symm)).disjoint,
    (separate χ hu hv (rings_covers u v R) (rings_covers u v H) d₂
      (fun x hx y hy => (mem_filter.mp (mem_sdiff.mp (sub hx)).1).2.trans (hmono y hy).symm)).disjoint⟩


/-- Choose precisely the required number of holes in the unused part. -/
theorem reserve (hu : χ u = 1) (hv : χ v = -1) (g : Guarded u v χ a I C U)
    (one : ∀ i ∈ I, Attains u v Δ (U i) (k i) (E i)) {d : ℕ}
    (hd : d ≤ Fintype.card (Spins T) / 9 - (∑ i ∈ I, (C i).card)) :
    ∃ H ⊆ cellsOf χ a \ I.biUnion C, H.card = d ∧ ∃ X, Disjoint X (rings u v H) ∧
      Attains u v Δ X
        ((∑ i ∈ I, k i) + (Fintype.card (Spins T) / 9 - (∑ i ∈ I, (C i).card) - d))
        (∑ i ∈ I, E i) := by
  have h : d ≤ (cellsOf χ a \ I.biUnion C).card := by
    have h₁ := card_sdiff_add_card_eq_card g.subset
    have h₂ := Plateau.spin_count u χ hu a
    rw [g.card] at h₁
    omega
  obtain ⟨H, hH, hc⟩ := exists_subset_card_eq h
  obtain ⟨X, hx, dis⟩ := with_holes hu hv g one hH
  rw [hc] at hx
  exact ⟨H, hH, hc, X, dis, hx⟩

/-- Apply the checked signed-excess selection to actual target-space states.
Index the selected list by positions so repeated cell data cause no loss. -/
theorem selected (hu : χ u = 1) (hv : χ v = -1) {m t r : ℕ}
    {xs ys : List α} {n : α → ℕ} {e : α → ℝ}
    (sel : Repacking m t r (Fintype.card (Spins T) / 9) n e xs ys)
    {B : Fin ys.length → Finset T} {V : Fin ys.length → Finset (Spins T)}
    (g : Guarded u v χ a univ B V) (hc : ∀ i, (B i).card = r)
    (one : ∀ i, Attains u v Δ (V i) (n ys[i.val]) (e ys[i.val])) :
    (ys.map e).sum ≤ (xs.map e).sum ∧
    ∃ H ⊆ cellsOf χ a \ univ.biUnion B, H.card = holes (cellCharge r n) m ys ∧
      ∃ X, Disjoint X (rings u v H) ∧
        Attains u v Δ X (Fintype.card (Spins T) / 9 + m) (ys.map e).sum := by
  have hb : (∑ i, (B i).card) = ys.length * r := by
    simp only [hc, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hd := le_trans (le_of_lt sel.enough) sel.spare_le
  rw [← hb] at hd
  obtain ⟨H, hH, hcard, X, hX, att⟩ := reserve (Δ := Δ) hu hv g
    (k := fun i : Fin ys.length => n ys[i.val]) (E := fun i : Fin ys.length => e ys[i.val]) (fun i _ => one i) hd
  rw [Fin.sum_univ_fun_getElem, Fin.sum_univ_fun_getElem, hb, sel.restored] at att
  exact ⟨sel.cost_le, H, hH, hcard, X, hX, att⟩

/-- From an entire list of exact source occupations to a physical target
state, given the guarded realizations of the computed selected cells. -/
theorem repack_and_stitch (hu : χ u = 1) (hv : χ v = -1)
    {m t r : ℕ} {xs : List α} (n : α → ℕ) (e : α → ℝ)
    (hm : 0 < m) (ht : 9 * m ≤ t * t) (hq : t * t * r ≤ Fintype.card (Spins T) / 9)
    (hsector : (xs.map n).sum = xs.length * r + m)
    (hcap : ∀ x ∈ xs, n x ≤ 9 * r) (hn : ∀ x ∈ xs, 0 ≤ e x)
    (realize : let ys := choose (cellCharge r n) m xs
      ∃ B : Fin ys.length → Finset T, ∃ V : Fin ys.length → Finset (Spins T),
        Guarded u v χ a univ B V ∧ (∀ i, (B i).card = r) ∧
        ∀ i, Attains u v Δ (V i) (n ys[i.val]) (e ys[i.val])) :
    ∃ X w, Attains u v Δ X (Fintype.card (Spins T) / 9 + m) w ∧ w ≤ (xs.map e).sum := by
  letI : Std.IsPreorder ℝ := ⟨fun _ => le_rfl, fun _ _ _ => le_trans⟩
  have sel := repackIn n e zero_add add_le_add hm ht hq hsector hcap hn
  obtain ⟨B, V, g, hc, one⟩ := realize
  obtain ⟨hle, _, _, _, X, _, att⟩ := selected hu hv sel g hc one
  exact ⟨X, _, att, hle⟩

/-- Each independent packet replaces r rings by r + 1 particles. The
packet support and the number of packets need not match a fixed template. -/
theorem copies (hu : χ u = 1) (hv : χ v = -1) (g : Guarded u v χ a I C U)
    {r : ℕ} (hc : ∀ i ∈ I, (C i).card = r)
    (one : ∀ i ∈ I, Attains u v Δ (U i) (r + 1) ε) :
    ∃ X, Attains u v Δ X (Fintype.card (Spins T) / 9 + I.card) (I.card * ε) := by
  have hsub := card_le_card g.subset
  have hq := Plateau.spin_count u χ hu a
  have hcard : (∑ i ∈ I, (C i).card) = I.card * r := by
    rw [sum_congr rfl (g := fun _ => r) hc, sum_const, smul_eq_mul]
  rw [g.card, hcard] at hsub
  obtain ⟨X, att, _⟩ := with_holes hu hv g (k := fun _ => r + 1) (E := fun _ => ε)
    one (H := ∅) (empty_subset _)
  have hnum : I.card * (r + 1) + (Fintype.card (Spins T) / 9 - I.card * r) =
      Fintype.card (Spins T) / 9 + I.card := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [hcard, card_empty, Nat.sub_zero, sum_const, smul_eq_mul, hnum,
    sum_const, nsmul_eq_mul] at att
  exact ⟨X, att⟩

/-- Shifted energy estimate used for a positive-density packet trial. -/
theorem copies_bound (hu : χ u = 1) (hv : χ v = -1) (g : Guarded u v χ a I C U)
    {r : ℕ} (hc : ∀ i ∈ I, (C i).card = r)
    (one : ∀ i ∈ I, Attains u v Δ (U i) (r + 1) ε) (μ : ℝ) :
    bottom (xxz u v Δ (1 + 2 * Δ - μ)) - line T Δ μ ≤ I.card * (ε - μ) := by
  obtain ⟨_, h⟩ := copies hu hv g hc one
  exact variational μ h

end Kagome.Endpoint.Stitch
