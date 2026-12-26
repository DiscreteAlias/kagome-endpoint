import Kagome.Certificate.Basis

/-!
Kernel proofs about the six-spin basis used by the contraction. Distinct
basis vectors can overlap in the occupation basis only in the one-flip
sector. This reduces the off-diagonal calculation to six modes.
-/

set_option autoImplicit false

namespace Kagome.Certificate

private theorem oneFlip_support {m : Nat} {a b c d e f : Int}
    (h : oneFlip m a b c d e f ≠ 0) : m < 64 ∧ pop6 m = 1 := by
  unfold oneFlip at h
  split at h <;> first | decide +kernel | contradiction

/-- Every supported occupation has the specified number of flips. Outside
the one-flip sector the mask already identifies its unique label. -/
theorem basis_support {j m : Nat} (h : basis j m ≠ 0) :
    j < 64 ∧ m < 64 ∧ pop6 m = flips j ∧
    (pop6 m ≠ 1 → j = if m = 0 then 1 else m) := by
  unfold basis at h
  split at h
  all_goals first
    | obtain ⟨hm, hp⟩ := oneFlip_support h
      exact ⟨by decide, hm, hp.trans (by decide), fun hn => False.elim (hn hp)⟩
    | split at h <;> try contradiction
  · subst m
    decide
  · have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    have hj : j < 64 := by omega
    have he : m = j := by omega
    simp [he, hj, flips, h0, h1]

theorem basis_occupation {j m : Nat} (h : basis j m ≠ 0) : pop6 m = flips j :=
  (basis_support h).2.2.1

private def mode (i : Fin 6) : Nat := if i.val = 0 then 0 else 1 <<< i.val

private theorem single_modes : ∀ j : Fin 64, flips j.val = 1 → ∃ i : Fin 6, mode i = j.val := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem mode_orthogonal : ∀ i k : Fin 6,
    mode i ≠ mode k → gram (mode i) (mode k) = 0 := by
  decide +kernel

private theorem gram_disjoint {j k : Nat} (h : ∀ m, basis j m * basis k m = 0) :
    gram j k = 0 := by
  suffices ∀ xs : List Nat, xs.foldl (fun acc m => acc + basis j m * basis k m) 0 = 0 from
    this (List.range 64)
  intro xs
  induction xs with
  | nil => rfl
  | cons m _ ih => rw [List.foldl_cons, h m, Int.add_zero, ih]

/-- Off-diagonal overlaps vanish. The labels need no range hypotheses. -/
theorem gram_orthogonal {j k : Nat} (ne : j ≠ k) : gram j k = 0 := by
  by_cases overlap : ∃ m, basis j m ≠ 0 ∧ basis k m ≠ 0
  · obtain ⟨m, u, v⟩ := overlap
    obtain ⟨hj, _, pj, qj⟩ := basis_support u
    obtain ⟨hk, _, pk, qk⟩ := basis_support v
    have single : pop6 m = 1 := by
      by_cases h : pop6 m = 1
      · exact h
      · exact False.elim (ne ((qj h).trans (qk h).symm))
    obtain ⟨a, ha⟩ := single_modes ⟨j, hj⟩ (pj.symm.trans single)
    obtain ⟨b, hb⟩ := single_modes ⟨k, hk⟩ (pk.symm.trans single)
    change mode a = j at ha
    change mode b = k at hb
    subst j k
    exact mode_orthogonal a b ne
  · apply gram_disjoint
    intro m
    by_cases u : basis j m = 0
    · rw [u, Int.zero_mul]
    · have v : basis k m = 0 := by
        by_cases h : basis k m = 0
        · exact h
        · exact False.elim (overlap ⟨m, u, h⟩)
      rw [v, Int.mul_zero]

theorem gram_eq (j k : Nat) : gram j k = if j = k then weight j else 0 := by
  split
  next h => subst k; rfl
  next h => exact gram_orthogonal h

/-- Squared ring norms, including unit norm for the vacuum and all masks
with at least two flips. -/
def ringNorm (j : Nat) : Int :=
  if j = 0 ∨ j = 2 then 6 else
  if j = 4 ∨ j = 16 then 12 else
  if j = 8 ∨ j = 32 then 4 else 1

set_option maxHeartbeats 10000000 in
theorem weight_eq_norm : ∀ j : Fin 64, weight j.val = ringNorm j.val := by
  decide +kernel

theorem weight_positive (j : Fin 64) : 0 < weight j.val := by
  rw [weight_eq_norm]
  unfold ringNorm
  split
  · decide
  · split
    · decide
    · split <;> decide

theorem crystal_weight : weight 0 = 6 := weight_eq_norm ⟨0, by decide⟩

/-- All 64×64 entries of the Gram matrix in explicit diagonal form. -/
theorem gram_table (j k : Fin 64) :
    gram j.val k.val = if j = k then ringNorm j.val else 0 := by
  rw [gram_eq, weight_eq_norm]
  simp [Fin.ext_iff]

/-- Remove one spin at the end of a side. A requested output mask with
that site still occupied cannot result from its removal. -/
def lowerAt (j s m : Nat) : Int :=
  if m &&& (1 <<< s) = 0 then basis j (m ||| (1 <<< s)) else 0

set_option maxHeartbeats 2000000 in
/-- With an empty bridge the two remaining terms of the triangle lowering
operator cancel on every mask. The occupied-pair penalty vanishes as well. -/
theorem crystal_side : ∀ (s : Fin 6) (m : Fin 64),
    lowerAt 0 s.val m.val + lowerAt 0 ((s.val + 1) % 6) m.val = 0 ∧
    (m.val &&& (1 <<< s.val) ≠ 0 →
     m.val &&& (1 <<< ((s.val + 1) % 6)) ≠ 0 → basis 0 m.val = 0) := by
  decide +kernel

deriving instance DecidableEq for Entry

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
/-- The unchanged ring is annihilated by the cycle term of the actual
contraction, in both bra and ket positions, for both energy columns.
Replace range iteration by the equivalent list iteration before reduction. -/
theorem cycle_crystal : ∀ j : Fin 64,
    matrixElement .cycle 0 j.val = ⟨j.val, 0, 0⟩ ∧
    matrixElement .cycle j.val 0 = ⟨0, 0, 0⟩ := by
  simp only [matrixElement, Std.Range.forIn_eq_forIn_range']
  decide +kernel

end Kagome.Certificate
