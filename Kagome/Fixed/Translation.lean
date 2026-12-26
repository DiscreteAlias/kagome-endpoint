import Kagome.Fixed.Projection

/-!
# How often a translated cut meets a vertex or a face

The translation is uniform over the *whole* torus. For any fixed vertex
`x`, at most nine residues in each coordinate put `x` in the corresponding
band. We prove this by constructing a covering list of origins, handling
the cyclic seam explicitly. The two coordinates need not be independent
in the subsequent union bounds.

`grid_count`, `grid_hits_count`, and `near_count` are the bounds for one
vertex, a list of vertices, and one face. The factors `ℓ` and `M*M` clear
the period and the cardinality of the space of translations.
-/

namespace Kagome.Fixed.Projection.Torus

variable {α β : Type}

theorem pairs_length (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  unfold pairs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem mem_pairs {x : α} {y : β} {xs : List α} {ys : List β}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x, y) ∈ pairs xs ys :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

theorem vertices_length (M : Nat) : (vertices M).length = M * M := by
  simp [vertices, pairs_length]

theorem faces_length (M : Nat) : (faces M).length = M * M * 2 := by
  simp [faces, pairs_length, vertices_length]

variable {M ℓ : Nat}

private theorem in_range (x : Fin M) : x ∈ List.finRange M := by
  simp [List.finRange, List.mem_ofFn]

/-- Recover a candidate origin from the index of a grid line and the
relative position in its radius-four band, numbered from zero to eight. -/
private def origin (ℓ : Nat) (x : Fin M) (u : Nat × Nat) : Fin M :=
  ⟨(x.val + M + 4 - (u.1 * ℓ + u.2)) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

private theorem offset_inverse (b x : Fin M) :
    (x.val + M - offset b x) % M = b.val := by
  unfold offset
  split
  · rw [show x.val + M - (x.val - b.val) = b.val + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  · rw [show x.val + M - (M + x.val - b.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]

/-- The right endpoint of the last period is the first line again. -/
private theorem origin_index (hℓ : ℓ ∣ M) (hl : 9 < ℓ) (b x : Fin M)
    (h : band ℓ (offset b x)) :
    ∃ j i, j < M / ℓ ∧ i < 9 ∧ origin ℓ x (j, i) = b := by
  obtain ⟨j, hlow, hhigh⟩ := h
  have he : M / ℓ * ℓ = M := Nat.div_mul_cancel hℓ
  have hpos : 0 < M / ℓ := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at he
    have := x.isLt
    omega
  have hd := offset_lt b x
  have hj : j ≤ M / ℓ := by
    apply Nat.le_of_not_lt
    intro ht
    have hmul := Nat.mul_le_mul_right ℓ ht
    rw [Nat.succ_mul, he] at hmul
    omega
  let i := offset b x + 4 - j * ℓ
  have hi : i < 9 := by unfold i; omega
  have heq : j * ℓ + i = offset b x + 4 := by unfold i; omega
  rcases Nat.lt_or_eq_of_le hj with lt | eq
  · refine ⟨j, i, lt, hi, ?_⟩
    apply Fin.ext
    change (x.val + M + 4 - (j * ℓ + i)) % M = b.val
    rw [heq, Nat.add_sub_add_right, offset_inverse]
  · refine ⟨0, i, hpos, hi, ?_⟩
    rw [eq, he] at heq
    apply Fin.ext
    change (x.val + M + 4 - (0 * ℓ + i)) % M = b.val
    rw [Nat.zero_mul, Nat.zero_add,
        show x.val + M + 4 - i = (x.val + M - offset b x) + M by omega,
        Nat.add_mod_right, offset_inverse]

/-- A list covering every origin whose band contains the given coordinate.
For a period of at most nine, the full list already suffices. -/
theorem band_cover (hℓ : ℓ ∣ M) (x : Fin M) :
    ∃ ys : List (Fin M), ℓ * ys.length ≤ 9 * M ∧
      ∀ b, band ℓ (offset b x) → b ∈ ys := by
  by_cases small : ℓ ≤ 9
  · refine ⟨List.finRange M, ?_, fun b _ => in_range b⟩
    rw [List.length_finRange]
    exact Nat.mul_le_mul_right M small
  · refine ⟨(pairs (List.range (M / ℓ)) (List.range 9)).map (origin ℓ x), ?_, ?_⟩
    · rw [List.length_map, pairs_length, List.length_range, List.length_range,
          ← Nat.mul_assoc, Nat.mul_comm ℓ, Nat.div_mul_cancel hℓ, Nat.mul_comm]
      exact Nat.le_refl _
    · intro b hb
      obtain ⟨j, i, hj, hi, he⟩ := origin_index hℓ (Nat.lt_of_not_ge small) b x hb
      exact List.mem_map.mpr ⟨(j, i), mem_pairs (List.mem_range.mpr hj) (List.mem_range.mpr hi), he⟩

/-- Probability at most `18 / ℓ` for a fixed vertex. -/
theorem grid_count (hℓ : ℓ ∣ M) (x : Vertex M) :
    ℓ * total (vertices M) (fun b => ind (grid ℓ b x)) ≤ 18 * (M * M) := by
  obtain ⟨xs, hxs, coverx⟩ := band_cover hℓ x.1
  obtain ⟨ys, hys, covery⟩ := band_cover hℓ x.2
  let all := List.finRange M
  have cover := total_cover (vertices_nodup M) (fun b => grid ℓ b x)
    (pairs xs all ++ pairs all ys) (by
      intro b _ hb
      apply List.mem_append.mpr
      rcases hb with hx | hy
      · exact .inl (mem_pairs (coverx _ hx) (in_range b.2))
      · exact .inr (mem_pairs (in_range b.1) (covery _ hy)))
  apply Nat.le_trans (Nat.mul_le_mul_left ℓ cover)
  unfold all
  rw [List.length_append, pairs_length, pairs_length, List.length_finRange,
      Nat.mul_comm M ys.length, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hx := Nat.mul_le_mul_right M hxs
  have hy := Nat.mul_le_mul_right M hys
  rw [Nat.mul_assoc 9] at hx hy
  omega

/-- Union bound for a fixed set of vertices. Repetitions are harmless. -/
theorem grid_hits_count (hℓ : ℓ ∣ M) (xs : List (Vertex M)) :
    ℓ * total (vertices M) (fun b => ind (∃ x, x ∈ xs ∧ grid ℓ b x)) ≤
      18 * (M * M) * xs.length := by
  induction xs with
  | nil => simp [total_zero, ind]
  | cons x xs ih =>
    have union (b : Vertex M) :
        ind (∃ y, y ∈ x :: xs ∧ grid ℓ b y) ≤
        ind (grid ℓ b x) + ind (∃ y, y ∈ xs ∧ grid ℓ b y) := by
      apply Nat.le_trans _ (ind_union _ _)
      apply ind_mono
      rintro ⟨y, hy, h⟩
      rcases List.mem_cons.mp hy with rfl | hm
      · exact .inl h
      · exact .inr ⟨y, hm, h⟩
    apply Nat.le_trans (Nat.mul_le_mul_left ℓ (total_mono (vertices M) union))
    rw [total_add, Nat.mul_add, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add ih (grid_count hℓ x)

/-- Probability at most `54 / ℓ` for a fixed face to meet the grid. -/
theorem near_count (hℓ : ℓ ∣ M) (v : Face M) :
    ℓ * total (vertices M) (fun b => ind ((model ℓ b).nearGrid v)) ≤ 54 * (M * M) := by
  let xs := [v.1, east v.1, third v]
  have cover (b : Vertex M) :
      ind ((model ℓ b).nearGrid v) ≤ ind (∃ x, x ∈ xs ∧ grid ℓ b x) := by
    apply ind_mono
    rintro ⟨x, hx, hit⟩
    exact ⟨x, by simpa [xs] using touches_corner hit, hx⟩
  apply Nat.le_trans (Nat.mul_le_mul_left ℓ (total_mono (vertices M) cover))
  apply Nat.le_trans (grid_hits_count hℓ xs)
  change 18 * (M * M) * 3 ≤ 54 * (M * M)
  omega

/-! ## Propagation on a grid avoiding exceptional sites -/

private theorem cycle_constant (f : Fin M → α) (h : ∀ i, f i = f (step i))
    (i j : Fin M) : f i = f j := by
  let z : Fin M := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have go (k : Nat) (hk : k < M) : f ⟨k, hk⟩ = f z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < M := by omega
      have e : step (⟨k, hk'⟩ : Fin M) = ⟨k + 1, hk⟩ := by simp [step, hk]
      rw [← e, ← h]
      exact ih hk'
  exact (go i.val i.isLt).trans (go j.val j.isLt).symm

/-- Connectivity in the form needed for winner propagation. A vertical
band connects to the horizontal line through the origin, and conversely. -/
theorem grid_constant (ℓ : Nat) (b : Vertex M) (f : Vertex M → α)
    (he : ∀ x, grid ℓ b x → grid ℓ b (east x) → f x = f (east x))
    (hn : ∀ x, grid ℓ b x → grid ℓ b (north x) → f x = f (north x))
    (x : Vertex M) (hx : grid ℓ b x) : f x = f b := by
  have base (i : Fin M) : band ℓ (offset i i) := ⟨0, by simp [offset]⟩
  have row (j : Fin M) (hj : band ℓ (offset b.2 j)) (i i' : Fin M) :
      f (i, j) = f (i', j) :=
    cycle_constant (fun k => f (k, j)) (fun k => he (k, j) (.inr hj) (.inr hj)) i i'
  have col (i : Fin M) (hi : band ℓ (offset b.1 i)) (j j' : Fin M) :
      f (i, j) = f (i, j') :=
    cycle_constant (fun k => f (i, k)) (fun k => hn (i, k) (.inl hi) (.inl hi)) j j'
  rcases hx with h | h
  · exact (col x.1 h x.2 b.2).trans (row b.2 (base b.2) x.1 b.1)
  · exact (row x.2 h x.1 b.1).trans (col b.1 (base b.1) x.2 b.2)

/-- The local input on a fixed configuration. `Pass` reads only the
incidence and colouring, so `model 1 x` here can be any translated grid.
The bad and jump sites together form `bad`. -/
structure Winners (s : Config (Edge M)) (bad : List (Vertex M)) where
  winner : Vertex M → Colour
  pass : ∀ x, x ∉ bad → (model 1 x).Pass s x (winner x)
  east_eq : ∀ x, x ∉ bad → east x ∉ bad → winner x = winner (east x)
  north_eq : ∀ x, x ∉ bad → north x ∉ bad → winner x = winner (north x)

variable {s : Config (Edge M)} {bad : List (Vertex M)}

theorem Winners.grid_pass (w : Winners s bad) (ℓ : Nat) (b : Vertex M)
    (miss : ∀ x, grid ℓ b x → x ∉ bad) : (model ℓ b).D s (w.winner b) := by
  intro x hx
  have same := grid_constant ℓ b w.winner
    (fun y hy he => w.east_eq y (miss y hy) (miss _ he))
    (fun y hy hn => w.north_eq y (miss y hy) (miss _ hn)) x hx
  rw [← same]
  exact w.pass x (miss x hx)

theorem Winners.Z_hits (w : Winners s bad) {b : Vertex M} (hz : (model ℓ b).Z s) :
    ∃ x, x ∈ bad ∧ grid ℓ b x := by
  apply Classical.byContradiction
  intro none
  exact hz ⟨_, w.grid_pass ℓ b (fun x hx hm => none ⟨x, hm, hx⟩)⟩

/-- The no-passing-colour event on one configuration, before averaging
over configurations or applying any estimate on the expected bad-set size. -/
theorem Z_count (hℓ : ℓ ∣ M) (w : Winners s bad) :
    ℓ * total (vertices M) (fun b => ind ((model ℓ b).Z s)) ≤
      18 * (M * M) * bad.length :=
  Nat.le_trans (Nat.mul_le_mul_left ℓ (total_mono (vertices M)
    (fun _ => ind_mono w.Z_hits))) (grid_hits_count hℓ bad)

theorem weighted_Z_count (hℓ : ℓ ∣ M)
    (samples : List (Config (Edge M))) (mass : Config (Edge M) → Nat)
    (exceptional : Config (Edge M) → List (Vertex M))
    (win : ∀ t, mass t ≠ 0 → Winners t (exceptional t)) :
    ℓ * total samples (fun t => mass t * total (vertices M) (fun b => ind ((model ℓ b).Z t))) ≤
      18 * (M * M) * total samples (fun t => mass t * (exceptional t).length) := by
  rw [← total_mul, ← total_mul]
  apply total_mono
  intro t
  by_cases ht : mass t = 0
  · simp [ht]
  · rw [Nat.mul_left_comm ℓ, Nat.mul_left_comm (18 * (M * M))]
    exact Nat.mul_le_mul_left _ (Z_count hℓ (win t ht))

end Kagome.Fixed.Projection.Torus
