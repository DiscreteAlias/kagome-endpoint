import Kagome.Endpoint.LocalSpinMap

/-!
The translated tests lie in the two actual rectangles of the projection.
The proof treats wrapping in both coordinates and does not round the
population of admissible translations. A separate scalar recurrence
absorbs the leftover exponential tail into the positive-excess budget.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.OpeningTests
open Finset LocalSpin Localization Filter Topology
open Kagome.Fixed.Projection.Torus
open Variational (Plane Sq point reducePoint)

abbrev I := Fin 3 × Fin 3

def δ (i : I) : Plane := ((i.1.val:ℤ)-1,(i.2.val:ℤ)-1)
variable {M : ℕ} [NeZero M]

def start (b : Vertex M) (i : Bool) : Sq M :=
  vertex M b + (((if i then M/2 else 0 : ℕ) : ZMod M),0)
def station (x : Sq M) (k : ℕ) : Sq M := x + (((16*k+3 : ℕ) : ZMod M),0)

def start_equiv (M : ℕ) [NeZero M] (i : Bool) : Vertex M ≃ Sq M :=
  (vertex M).trans (Equiv.addRight (((if i then M/2 else 0 : ℕ) : ZMod M),0))
theorem start_apply (i : Bool) (b : Vertex M) : start_equiv M i b = start b i := rfl

def station_equiv (M : ℕ) (k : ℕ) (z : Plane) : Sq M ≃ Sq M :=
  (Equiv.addRight (((16*k+3 : ℕ) : ZMod M),0)).trans (Equiv.addRight (reducePoint M z))

omit [NeZero M] in
theorem station_apply (k : ℕ) (z : Plane) (x : Sq M) :
    station_equiv M k z x = point (station x k) z := rfl

omit [NeZero M] in
private theorem small_mod {i j : ℤ} (a : 0 ≤ i) (b : i < (M:ℤ)) (c : 0 ≤ j)
    (d : j < (M:ℤ)) (e : (i : ZMod M) = (j : ZMod M)) : i = j := by
  have eq := (ZMod.intCast_eq_intCast_iff' _ _ _).mp e
  rwa [Int.emod_eq_of_lt a b,Int.emod_eq_of_lt c d] at eq

omit [NeZero M] in
private theorem off_cast (b y : Fin M) :
    (b.val : ZMod M) + (offset b y : ZMod M) = y.val := by
  unfold offset
  split
  next h => rw [Nat.cast_sub h]; abel
  next h =>
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,zero_add]; abel

omit [NeZero M] in
private theorem off_eq (b y : Fin M) (z : ℤ)
    (low : 0 ≤ z) (hi : z < (M : ℤ)) (eq : (y.val : ZMod M) = b.val + (z : ZMod M)) :
    (offset b y : ℤ) = z := by
  have ht : offset b y < M := by unfold offset; split <;> omega
  apply small_mod (M:=M) (by omega) (by omega) low hi
  push_cast
  exact add_left_cancel ((off_cast b y).trans eq)

theorem station_rect (b : Vertex M) (i : Bool) {k : ℕ} (hk : k < M/128)
    {y : Vertex M} {z : Plane} (hx : z.1.natAbs ≤ 2) (hy : z.2.natAbs ≤ 2)
    (eq : vertex M y = point (station (start b i) k) z) : rect b i y := by
  let h := if i then M/2 else 0
  have hle : h ≤ M / 2 := by unfold h; split <;> omega
  have ex : (y.1.val : ZMod M) = ((b.1.val : ZMod M) + h + ((16*k + 3 : ℕ) : ZMod M)) + z.1 :=
    congrArg Prod.fst eq
  have ey : (y.2.val : ZMod M) = ((b.2.val : ZMod M) + 0 + 0) + z.2 := congrArg Prod.snd eq
  rw [add_zero,add_zero] at ey
  have dx := off_eq b.1 y.1 ((h:ℤ) + ((16*k+3:ℕ):ℤ) + z.1) (by omega) (by omega)
    (by push_cast at ex ⊢; simp only [add_assoc] at ex ⊢; exact ex)
  change (h ≤ offset b.1 y.1 ∧ offset b.1 y.1 < h + M / 8) ∧ _
  refine ⟨by omega,?_⟩
  by_cases hg : 0 ≤ z.2
  · have dy := off_eq b.2 y.2 z.2 hg (by omega) ey
    exact Or.inl (by omega)
  · have dy := off_eq b.2 y.2 ((M:ℤ) + z.2) (by omega) (by omega) (by
      rw [Int.cast_add,Int.cast_natCast,ZMod.natCast_self,zero_add]
      exact ey)
    exact Or.inr (by omega)

omit [NeZero M] in
theorem station_ne (x : Sq M) {k l : ℕ} (hl : l < k) (hk : k < M/128) (r t : I) :
    point (station x k) (δ r) ≠ point (station x l) (δ t) := by
  intro eq
  have ex : (x.1 + ((16*k+3:ℕ) : ZMod M)) + ((δ r).1 : ZMod M) =
      (x.1 + ((16*l+3:ℕ) : ZMod M)) + ((δ t).1 : ZMod M) := congrArg Prod.fst eq
  rw [add_assoc,add_assoc] at ex
  have bounds (j : I) : -1 ≤ (δ j).1 ∧ (δ j).1 ≤ 1 := by
    simp only [δ]; omega
  obtain ⟨u,v⟩ := bounds r
  obtain ⟨a,b⟩ := bounds t
  have bad := small_mod (M:=M)
    (i:=((16*k+3:ℕ):ℤ) + (δ r).1) (j:=((16*l+3:ℕ):ℤ) + (δ t).1)
    (by omega) (by omega) (by omega) (by omega) (by
      rw [Int.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_natCast]
      exact add_left_cancel ex)
  omega

theorem recurrence {N : ℕ} (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ k < N, 163 * f (k+1) ≤ 162 * f k + 18 * c) :
    f N ≤ (162/163:ℝ)^N * f 0 + 18*c := by
  induction N with
  | zero => rw [pow_zero,one_mul]; linarith
  | succ n ih =>
    have last := ih (fun i hi => h i (by omega))
    rw [pow_succ,mul_right_comm]
    linarith only [h n (by omega),last]

theorem eventual_recurrence :
    ∀ᶠ M : ℕ in atTop, ∀ (f : ℕ → ℝ) (c : ℝ), 0 ≤ c → f 0 ≤ size M →
      (∀ k < M/128, 163 * f (k+1) ≤ 162 * f k + 18 * c) → f (M/128) ≤ 1 + 18*c := by
  have hd : Tendsto (fun m : ℕ => m/128) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (128*n)] with m hm
    omega
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 162/163) (by norm_num)).comp hd
  have s := h.const_mul ((256:ℝ)^2)
  rw [mul_zero] at s
  filter_upwards [eventually_ge_atTop 128, s.eventually (gt_mem_nhds zero_lt_one)]
    with m hm small
  change (256:ℝ)^2 * (((m/128:ℕ):ℝ)^2 * (162/163:ℝ)^(m/128)) < 1 at small
  intro f c hc top step
  refine (recurrence f c hc step).trans (add_le_add ?_ le_rfl)
  apply le_trans (mul_le_mul_of_nonneg_left top (by positivity))
  apply le_trans _ small.le
  rw [← mul_assoc,← mul_pow,mul_comm _ (size m),size,← sq]
  have b : (m:ℝ) ≤ 256 * ((m/128:ℕ):ℝ) := by
    exact_mod_cast (show m ≤ 256 * (m/128) by omega)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b _) (by positivity)

end Kagome.Endpoint.OpeningTests

