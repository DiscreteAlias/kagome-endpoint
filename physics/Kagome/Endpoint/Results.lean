import Kagome.Endpoint.Convergence
import Kagome.Endpoint.Periodic

/-! Conclusions whose proofs use both branches, and the precise square threshold. -/
set_option autoImplicit false
namespace Kagome.Endpoint
open Variational Filter Topology Certificate

theorem endpoint_comparison {Δ : ℝ} (h : -(1/2) ≤ Δ) (m : ℕ) :
    bulkWidth Δ ≤ ε 1 Δ ∧ limsup (fun n => E n m Δ) atTop ≤ ε m Δ ∧
    0 ≤ ε m Δ ∧ ε m Δ ≤ m * (2 + Δ) :=
  ⟨bulk_le_plane h (Convergence.plane_nonempty 1 Δ), Convergence.upper_limit m h,
    Convergence.plane_bounds m h⟩

/-- For one *fixed* n, a realized packet would bound the cost of all
sufficiently large systems, with no use of a convergence theorem. -/
theorem fixed_packet_bounds {s : Sheet} {k : ℕ} {Δ : ℝ} (h : -(1/2) ≤ Δ)
    (hd : 0 < s.D) (hk : 0 < k) (r : PacketRealization s k) :
    bulkWidth Δ ≤ packetPrice s Δ k ∧
    ∀ᶠ n in atTop, finiteWidth n Δ ≤ E n 1 Δ ∧ E n 1 Δ ≤ packetPrice s Δ k := by
  have w := r.patch hd hk Δ
  refine ⟨bulk_le_patch h w,?_⟩
  filter_upwards [w.eventually_periodic,w.eventually_bounds h] with n mem le
  exact ⟨finite_le_E h ⟨_,mem⟩,le.2⟩

private theorem tiny (k : ℕ) (h : k = 1 ∨ k = 2) : ¬ packetPrice large 1 k < 51/400 := by
  rw [packet_one,large_data.2.1]
  have t : ∀ i : Fin 3, 51 * (2 * 46655963626839540 * (i.val : ℤ) * i.val) ≤
      400 * large.twice i.val := by decide +kernel
  have hk : 51 * (2 * 46655963626839540 * (k : ℤ) * k) ≤ 400 * large.twice k :=
    t ⟨k, by omega⟩
  have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [not_lt,div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ (400:ℝ)]
  exact_mod_cast hk

/-- Minimal square side for this exact table. This is an arithmetic
statement about packet prices, independent of physical realization. -/
theorem threshold {k : ℕ} (hk : 0 < k) :
    packetPrice large 1 k < 51/400 ↔ 28208 ≤ k := by
  by_cases lo : k < 3
  · exact iff_of_false (tiny k (by omega)) (by omega)
  rw [large_polynomial (by omega : 3 ≤ k),div_lt_div_iff₀ (by positivity) (by norm_num)]
  have a : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  constructor
  · intro lt
    by_contra! low
    have b : (k:ℝ) ≤ 28207 := by exact_mod_cast (show k ≤ 28207 by omega)
    have q := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
    linarith only [q,a,b,lt]
  · intro high
    have b : (28208:ℝ) ≤ k := by exact_mod_cast high
    linarith only [sq_nonneg ((k:ℝ)-28208),b]

end Kagome.Endpoint

