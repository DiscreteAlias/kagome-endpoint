import Std

/-!
# Pointwise projection estimate for the fixed-excess cut

The spin configurations here are occupations of edges of the fine lattice.
For a fixed grid we form the set `D` of passing colours, and for each face the
union `Dv` of such sets over *all* completions. Only after taking this union
do we test for a singleton. `P` selects the state, while `T` depends on exterior
spins alone.

The main estimate is `Geometry.repair_bound`. No probability, Hilbert space,
number-sector, or separation-of-energies hypothesis enters the pointwise
argument. Finite sums are over lists, so the six-face hypothesis counts
multiplicity. The triangular instance below uses lists without repeats.
-/

namespace Kagome.Fixed.Projection

abbrev Colour := Fin 3
abbrev Config (E : Type) := E → Bool

/-- A fixed grid and its two test rectangles on an incidence geometry. -/
structure Geometry (V E F : Type) where
  incident : V → E → Prop
  onFace : F → E → Prop
  colour : V → Colour
  grid : V → Prop
  rect : Bool → V → Prop

/-- `Only p a` says the entire set picked out by `p` is the singleton `{a}`. -/
def Only (p : Colour → Prop) (a : Colour) : Prop :=
  p a ∧ ∀ d, p d → d = a

theorem only_congr {p q : Colour → Prop} (h : ∀ d, p d ↔ q d) (a : Colour) :
    Only p a ↔ Only q a := by
  rw [show p = q from funext fun d => propext (h d)]

namespace Geometry

variable {V E F : Type} (g : Geometry V E F)

/-- A face can change a vertex test exactly through a shared edge. -/
def touches (v : F) (x : V) : Prop :=
  ∃ e, g.incident x e ∧ g.onFace v e

def nearGrid (v : F) : Prop :=
  ∃ x, g.grid x ∧ g.touches v x

/-- Every rectangle lies in the grid and each face misses at least one
rectangle, including the incident-edge supports of the vertex tests. -/
structure Separated : Prop where
  inside : ∀ i x, g.rect i x → g.grid x
  remote : ∀ v, ∃ i, ∀ x, g.rect i x → ¬ g.touches v x

def occupiedAt (s : Config E) (x : V) (e : E) : Prop :=
  g.incident x e ∧ s e = true

/-- Each occupied incident edge touches colour `a`. If `x` has colour `a`
then exactly one of its incident edges is occupied. -/
def Pass (s : Config E) (x : V) (a : Colour) : Prop :=
  (∀ e, g.occupiedAt s x e → ∃ y, g.incident y e ∧ g.colour y = a) ∧
  (g.colour x = a →
    ∃ e, g.occupiedAt s x e ∧ ∀ e', g.occupiedAt s x e' → e' = e)

def D (s : Config E) (a : Colour) : Prop :=
  ∀ x, g.grid x → g.Pass s x a

def Outside (v : F) (s t : Config E) : Prop :=
  ∀ e, ¬ g.onFace v e → s e = t e

/-- There is no restriction on the amplitude or number of the completion. -/
def Dv (v : F) (s : Config E) (a : Colour) : Prop :=
  ∃ t, g.Outside v s t ∧ g.D t a

def P (s : Config E) (a : Colour) : Prop := Only (g.D s) a
def T (v : F) (s : Config E) (a : Colour) : Prop := Only (g.Dv v s) a

def Z (s : Config E) : Prop := ¬ ∃ a, g.D s a

def passesRect (s : Config E) (i : Bool) (a : Colour) : Prop :=
  ∀ x, g.rect i x → g.Pass s x a

def X (s : Config E) : Prop :=
  ∃ i a d, a ≠ d ∧ g.passesRect s i a ∧ g.passesRect s i d

def repair (s : Config E) (v : F) (d : Colour) : Prop :=
  g.Dv v s d ∧ ¬ g.D s d

def discrepancy (s : Config E) (v : F) (a : Colour) : Prop :=
  ¬ (g.P s a ↔ g.T v s a)

variable {g} {v : F} {s t : Config E} {x : V} {a d : Colour}

theorem pass_local (h : g.Outside v s t) (hx : ¬ g.touches v x) :
    g.Pass s x a ↔ g.Pass t x a := by
  have heq : g.occupiedAt s x = g.occupiedAt t x := by
    funext e
    apply propext
    constructor
    · rintro ⟨hi, hs⟩
      exact ⟨hi, (h e (fun he => hx ⟨e, hi, he⟩)).symm.trans hs⟩
    · rintro ⟨hi, ht⟩
      exact ⟨hi, (h e (fun he => hx ⟨e, hi, he⟩)).trans ht⟩
  unfold Pass
  rw [heq]

theorem D_subset_Dv (v : F) (h : g.D s a) : g.Dv v s a :=
  ⟨s, fun _ _ => rfl, h⟩

theorem Dv_exterior (h : g.Outside v s t) (a : Colour) :
    g.Dv v s a ↔ g.Dv v t a := by
  constructor
  · rintro ⟨u, hu, hd⟩
    exact ⟨u, fun e he => (h e he).symm.trans (hu e he), hd⟩
  · rintro ⟨u, hu, hd⟩
    exact ⟨u, fun e he => (h e he).trans (hu e he), hd⟩

theorem T_exterior (h : g.Outside v s t) (a : Colour) :
    g.T v s a ↔ g.T v t a :=
  only_congr (Dv_exterior h) a

theorem P_disjoint (ha : g.P s a) (hd : g.P s d) : a = d := hd.2 a ha.1

theorem T_disjoint (ha : g.T v s a) (hd : g.T v s d) : a = d := hd.2 a ha.1

theorem P_T_compatible (ha : g.P s a) (hd : g.T v s d) : a = d :=
  hd.2 a (D_subset_Dv v ha.1)

theorem discrepancy_cases (h : g.discrepancy s v a) :
    g.P s a ∨ g.T v s a := by
  by_cases hp : g.P s a
  · exact .inl hp
  · exact .inr (Classical.byContradiction fun ht =>
      h ⟨fun p => (hp p).elim, fun t' => (ht t').elim⟩)

/-- Nesting rules out two different changes on the same face. -/
theorem discrepancy_unique (ha : g.discrepancy s v a) (hd : g.discrepancy s v d) :
    a = d := by
  rcases discrepancy_cases ha with p | u <;> rcases discrepancy_cases hd with q | w
  · exact P_disjoint p q
  · exact P_T_compatible p w
  · exact (P_T_compatible q u).symm
  · exact T_disjoint u w

theorem discrepancy_repair (h : g.discrepancy s v a) : ∃ d, g.repair s v d := by
  apply Classical.byContradiction
  intro none
  apply h
  apply only_congr
  intro d
  exact ⟨D_subset_Dv v, fun hd => Classical.byContradiction fun fail =>
    none ⟨d, hd, fail⟩⟩

/-- This witness is chosen without a face argument. -/
theorem failed_vertex (h : ¬ g.D s d) : ∃ x, g.grid x ∧ ¬ g.Pass s x d := by
  apply Classical.byContradiction
  intro none
  exact h (fun x hx => Classical.byContradiction fun fail => none ⟨x, hx, fail⟩)

theorem repair_touches (hx : g.grid x) (hf : ¬ g.Pass s x d)
    (h : g.repair s v d) : g.touches v x := by
  obtain ⟨t, hout, hd⟩ := h.1
  exact Classical.byContradiction fun miss => hf ((pass_local hout miss).mpr (hd x hx))

theorem discrepancy_near (h : g.discrepancy s v a) : g.nearGrid v := by
  obtain ⟨d, hr⟩ := discrepancy_repair h
  obtain ⟨y, hy, hf⟩ := failed_vertex hr.2
  exact ⟨y, hy, repair_touches hy hf hr⟩

theorem P_iff_T_far (hv : ¬ g.nearGrid v) (s : Config E) (a : Colour) :
    g.P s a ↔ g.T v s a :=
  Classical.byContradiction fun h => hv (discrepancy_near h)

theorem P_exterior_far (hv : ¬ g.nearGrid v) (h : g.Outside v s t) (a : Colour) :
    g.P s a ↔ g.P t a :=
  (P_iff_T_far hv s a).trans ((T_exterior h a).trans (P_iff_T_far hv t a).symm)

/-- A retained branch is supported on empty cut bridges once the geometric
argument puts an endpoint on the grid and excludes the selected colour. -/
theorem P_empty_edge {e : E} (hp : g.P s a) (hx : g.grid x) (hi : g.incident x e)
    (away : ∀ y, g.incident y e → g.colour y ≠ a) : s e = false := by
  cases he : s e with
  | false => rfl
  | true =>
    obtain ⟨y, hy, ha⟩ := (hp.1 x hx).1 e ⟨hi, he⟩
    exact (away y hy ha).elim

theorem passes_rect_of_D (sep : g.Separated) (h : g.D s a) (i : Bool) :
    g.passesRect s i a :=
  fun y hy => h y (sep.inside i y hy)

/-- If a colour already passes, a newly possible colour passes beside it
on the rectangle missed by the repairing face. -/
theorem repair_exceptional (sep : g.Separated) (h : g.repair s v d) :
    g.Z s ∨ g.X s := by
  by_cases hz : ∃ a, g.D s a
  · obtain ⟨old, ho⟩ := hz
    obtain ⟨i, hi⟩ := sep.remote v
    obtain ⟨u, hout, hd⟩ := h.1
    refine .inr ⟨i, old, d, fun eq => h.2 (eq ▸ ho), passes_rect_of_D sep ho i, ?_⟩
    intro y hy
    exact (pass_local hout (hi y hy)).mpr (passes_rect_of_D sep hd i y hy)
  · exact .inl hz

theorem discrepancy_exceptional (sep : g.Separated) (h : g.discrepancy s v a) :
    g.Z s ∨ g.X s := by
  obtain ⟨_, hr⟩ := discrepancy_repair h
  exact repair_exceptional sep hr

/-- Failure to retain any branch is covered by the same two events. -/
theorem retained_or_exceptional (sep : g.Separated) (s : Config E) :
    (∃ a, g.P s a) ∨ (g.Z s ∨ g.X s) := by
  by_cases hz : ∃ a, g.D s a
  · obtain ⟨c, hc⟩ := hz
    by_cases hx : g.X s
    · exact .inr (.inr hx)
    · refine .inl ⟨c, hc, fun b hb => Classical.byContradiction fun ne => ?_⟩
      exact hx ⟨false, b, c, ne, passes_rect_of_D sep hb false, passes_rect_of_D sep hc false⟩
  · exact .inr (.inl hz)

end Geometry

/-! ## Indicators and finite sums -/

noncomputable section

def ind (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases hp : p <;> simp [ind, hp]

theorem ind_le {p : Prop} {n : Nat} (h : p → 1 ≤ n) : ind p ≤ n := by
  by_cases hp : p
  · rw [ind_true hp]
    exact h hp
  · rw [ind_false hp]
    exact Nat.zero_le _

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q :=
  ind_le fun hp => Nat.le_of_eq (ind_true (h hp)).symm

theorem ind_union (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  apply ind_le
  rintro (hp | hq)
  · rw [ind_true hp]
    omega
  · rw [ind_true hq]
    omega

/-- Subtract in the integers before taking absolute value. -/
def sqDiff (p q : Prop) : Nat :=
  ((ind p : Int) - (ind q : Int)).natAbs ^ 2

theorem sqDiff_eq (p q : Prop) : sqDiff p q = ind (¬ (p ↔ q)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [sqDiff, ind, hp, hq]

def sum3 (w : Colour → Nat) := w 0 + w 1 + w 2

theorem colour_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega

theorem one_le_sum3 {p : Colour → Prop} (h : ∃ a, p a) :
    1 ≤ sum3 (fun a => ind (p a)) := by
  obtain ⟨a, ha⟩ := h
  have hc := colour_cases a
  rcases hc with e | e | e <;> subst a <;> simp only [sum3] <;> rw [ind_true ha] <;> omega

theorem sum3_unique {p : Colour → Prop} (h : ∀ {a b}, p a → p b → a = b) :
    sum3 (fun a => ind (p a)) = ind (∃ a, p a) := by
  by_cases some : ∃ a, p a
  · rw [ind_true some]
    obtain ⟨a, ha⟩ := some
    have eq : ∀ b, p b ↔ b = a := fun b => ⟨fun hb => h hb ha, fun e => e.symm ▸ ha⟩
    have hc := colour_cases a
    rcases hc with e | e | e <;> subst a <;> simp [sum3, eq, ind]
  · have none : ∀ a, ¬ p a := fun a ha => some ⟨a, ha⟩
    rw [ind_false some]
    simp [sum3, ind, none]

def total {α : Type} (xs : List α) (w : α → Nat) : Nat := (xs.map w).sum

variable {α : Type}

@[simp] theorem total_nil (w : α → Nat) : total [] w = 0 := rfl

@[simp] theorem total_cons (x : α) (xs : List α) (w : α → Nat) :
    total (x :: xs) w = w x + total xs w := by simp [total]

theorem total_zero {w : α → Nat} (xs : List α) (h : ∀ x, w x = 0) :
    total xs w = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total_cons, h x, ih]

theorem total_mono {u w : α → Nat} (xs : List α) (h : ∀ x, u x ≤ w x) :
    total xs u ≤ total xs w := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h x) ih

theorem total_add (xs : List α) (u w : α → Nat) :
    total xs (fun x => u x + w x) = total xs u + total xs w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons, total_cons, total_cons, ih]
    omega

theorem total_mul (xs : List α) (k : Nat) (w : α → Nat) :
    total xs (fun x => k * w x) = k * total xs w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons, total_cons, ih, Nat.mul_add]

namespace Geometry

variable {V E F : Type} (g : Geometry V E F)

/-- Incidence is counted with multiplicity in the chosen list. -/
def SixFaces (faces : List F) : Prop :=
  ∀ x, g.grid x → total faces (fun v => ind (g.touches v x)) ≤ 6

def errorAt (s : Config E) (v : F) : Nat :=
  sum3 (fun a => sqDiff (g.P s a) (g.T v s a))

def retained (s : Config E) : Nat := sum3 (fun a => ind (g.P s a))

variable {g} {faces : List F}

theorem errorAt_eq (g : Geometry V E F) (s : Config E) (v : F) :
    g.errorAt s v = ind (∃ a, g.discrepancy s v a) := by
  unfold errorAt
  rw [show (fun a => sqDiff (g.P s a) (g.T v s a)) =
           (fun a => ind (g.discrepancy s v a)) from funext fun _ => sqDiff_eq _ _]
  exact sum3_unique discrepancy_unique

theorem errorAt_le_one (g : Geometry V E F) (s : Config E) (v : F) :
    g.errorAt s v ≤ 1 := by
  rw [errorAt_eq]
  exact ind_le_one _

theorem errorAt_far {v : F} (hv : ¬ g.nearGrid v) (s : Config E) :
    g.errorAt s v = 0 := by
  rw [errorAt_eq]
  exact ind_false fun ⟨_, h⟩ => hv (discrepancy_near h)

theorem retained_eq (g : Geometry V E F) (s : Config E) :
    g.retained s = ind (∃ a, g.P s a) :=
  sum3_unique P_disjoint

theorem retained_le_one (g : Geometry V E F) (s : Config E) :
    g.retained s ≤ 1 := by
  rw [retained_eq]
  exact ind_le_one _

theorem retention (sep : g.Separated) (s : Config E) :
    1 ≤ g.retained s + ind (g.Z s ∨ g.X s) := by
  rw [retained_eq]
  rcases retained_or_exceptional sep s with h | h <;> rw [ind_true h] <;> omega

/-- Choose the failed vertex once, before entering the sum over faces. -/
theorem repairs_per_colour (six : g.SixFaces faces) (s : Config E) (d : Colour) :
    total faces (fun v => ind (g.repair s v d)) ≤ 6 := by
  by_cases hd : g.D s d
  · rw [total_zero faces (fun v => ind_false (fun h : g.repair s v d => h.2 hd))]
    exact Nat.zero_le _
  · obtain ⟨x, hx, hf⟩ := failed_vertex hd
    exact Nat.le_trans (total_mono faces (fun _ => ind_mono (repair_touches hx hf))) (six x hx)

/-- Three possible new colours and at most six faces per colour. -/
theorem error_total_le (six : g.SixFaces faces) (s : Config E) :
    total faces (g.errorAt s) ≤ 18 := by
  have charge (v : F) :
      g.errorAt s v ≤ sum3 (fun d => ind (g.repair s v d)) := by
    rw [errorAt_eq]
    exact ind_le fun ⟨_, h⟩ => one_le_sum3 (discrepancy_repair h)
  apply Nat.le_trans (total_mono faces charge)
  simp only [sum3]
  rw [total_add, total_add]
  have h0 := repairs_per_colour six s 0
  have h1 := repairs_per_colour six s 1
  have h2 := repairs_per_colour six s 2
  omega

/-- Pointwise repair bound, including vanishing outside the two exceptional events. -/
theorem repair_bound (sep : g.Separated) (six : g.SixFaces faces) (s : Config E) :
    total faces (g.errorAt s) ≤ 18 * ind (g.Z s ∨ g.X s) := by
  by_cases h : g.Z s ∨ g.X s
  · rw [ind_true h, Nat.mul_one]
    exact error_total_le six s
  · rw [ind_false h, Nat.mul_zero]
    apply Nat.le_of_eq
    apply total_zero
    intro v
    rw [errorAt_eq]
    exact ind_false fun ⟨_, ha⟩ => h (discrepancy_exceptional sep ha)

/-- Sum over a finite sample with arbitrary natural weights. This is also
the common-denominator form for nonnegative rational masses. -/
theorem weighted_repair_bound (sep : g.Separated) (six : g.SixFaces faces)
    (samples : List (Config E)) (w : Config E → Nat) :
    total samples (fun s => w s * total faces (g.errorAt s)) ≤
      18 * total samples (fun s => w s * ind (g.Z s ∨ g.X s)) := by
  rw [← total_mul]
  apply total_mono
  intro s
  rw [Nat.mul_left_comm 18]
  exact Nat.mul_le_mul_left (w s) (repair_bound sep six s)

theorem weighted_retention (sep : g.Separated)
    (samples : List (Config E)) (w : Config E → Nat) :
    total samples w ≤ total samples (fun s => w s * g.retained s) +
      total samples (fun s => w s * ind (g.Z s ∨ g.X s)) := by
  rw [← total_add]
  apply total_mono
  intro s
  rw [← Nat.mul_add]
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one (w s)).symm) (Nat.mul_le_mul_left (w s) (retention sep s))

end Geometry
end

/-- Counting lemma for a finite cover. The list on the right may repeat
elements, so coincident candidate faces on small tori cause no problem. -/
theorem total_cover {α : Type} {xs : List α} (hn : xs.Nodup) (p : α → Prop)
    (ys : List α) (h : ∀ x, x ∈ xs → p x → x ∈ ys) :
    total xs (fun x => ind (p x)) ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx, rest⟩ := List.nodup_cons.mp hn
    rw [total_cons]
    by_cases hp : p x
    · have hm := h x List.mem_cons_self hp
      have htail := ih rest (ys.erase x) (by
        intro y hy hpy
        have ne : y ≠ x := fun he => hx (he ▸ hy)
        exact (List.mem_erase_of_ne ne).mpr (h y (List.mem_cons_of_mem _ hy) hpy))
      have hpos := List.length_pos_of_mem hm
      rw [List.length_erase_of_mem hm] at htail
      simp only [ind_true hp]
      omega
    · simp only [ind_false hp, Nat.zero_add]
      exact ih rest ys fun y hy => h y (List.mem_cons_of_mem _ hy)

/-! ## Periodic triangular lattice

The three directed edge labels are the displacements (1,0), (0,-1),
and (-1,1). The face based at `w` has horizontal edge from `w` to `east w`.
Its third corner is either `north w` or `south (east w)`.
-/

namespace Torus

abbrev Vertex (M : Nat) := Fin M × Fin M

inductive Direction | east | south | northwest
  deriving DecidableEq

abbrev Edge (M : Nat) := Vertex M × Direction
abbrev Face (M : Nat) := Vertex M × Bool

variable {M : Nat}

def step (x : Fin M) : Fin M :=
  if h : x.val + 1 < M then ⟨x.val + 1, h⟩ else ⟨0, by omega⟩

def back (x : Fin M) : Fin M :=
  if x.val = 0 then ⟨M - 1, by have := x.isLt; omega⟩ else ⟨x.val - 1, by omega⟩

@[simp] theorem back_step (x : Fin M) : back (step x) = x := by
  apply Fin.ext
  unfold back step
  split <;> split <;> simp_all <;> omega

@[simp] theorem step_back (x : Fin M) : step (back x) = x := by
  apply Fin.ext
  unfold back
  split <;> unfold step <;> dsimp <;> split <;> dsimp <;> omega

def east  (w : Vertex M) : Vertex M := (step w.1, w.2)
def west  (w : Vertex M) : Vertex M := (back w.1, w.2)
def north (w : Vertex M) : Vertex M := (w.1, step w.2)
def south (w : Vertex M) : Vertex M := (w.1, back w.2)

def endpoint : Edge M → Vertex M
  | (w, .east) => east w
  | (w, .south) => south w
  | (w, .northwest) => north (west w)

def boundary (v : Face M) (e : Edge M) : Prop :=
  e = (v.1, .east) ∨
    if v.2 then e = (east v.1, .northwest) ∨ e = (north v.1, .south)
    else e = (east v.1, .south) ∨ e = (south (east v.1), .northwest)

def third (v : Face M) : Vertex M :=
  if v.2 then north v.1 else south (east v.1)

def colour (x : Vertex M) : Colour :=
  ⟨(((x.1.val : Int) - x.2.val) % 3).toNat, by omega⟩

/-- Forward coordinate offset from the translated origin. -/
def offset (b x : Fin M) : Nat :=
  if b.val ≤ x.val then x.val - b.val else M + x.val - b.val

/-- Radius four about a multiple of the grid period. -/
def band (ℓ d : Nat) : Prop := ∃ k, d ≤ k * ℓ + 4 ∧ k * ℓ ≤ d + 4

def grid (ℓ : Nat) (b x : Vertex M) : Prop :=
  band ℓ (offset b.1 x.1) ∨ band ℓ (offset b.2 x.2)

/-- Half-width three, length `M / 8`, starts at offsets zero and `M / 2`. -/
def rect (b : Vertex M) (i : Bool) (x : Vertex M) : Prop :=
  let h := if i then M / 2 else 0
  let dx := offset b.1 x.1
  let dy := offset b.2 x.2
  (h ≤ dx ∧ dx < h + M / 8) ∧ (dy ≤ 3 ∨ M ≤ dy + 3)

def model (ℓ : Nat) (b : Vertex M) : Geometry (Vertex M) (Edge M) (Face M) where
  incident x e := x = e.1 ∨ x = endpoint e
  onFace := boundary
  colour := colour
  grid := grid ℓ b
  rect := rect b

variable {ℓ : Nat} {b x : Vertex M} {v : Face M}

theorem touches_corner (h : (model ℓ b).touches v x) :
    x = v.1 ∨ x = east v.1 ∨ x = third v := by
  obtain ⟨e, hi, hf⟩ := h
  change x = e.1 ∨ x = endpoint e at hi
  change boundary v e at hf
  rcases v with ⟨w, i⟩
  cases i <;> simp [boundary] at hf <;> rcases hf with rfl | rfl | rfl <;>
    simp [third, endpoint, east, west, south, north] at hi ⊢ <;> grind

/-- The six possible anchors and orientations of a face through `x`. -/
def through (x : Vertex M) : List (Face M) :=
  [(x, false), (x, true), (west x, false), (west x, true),
    (south x, true), (west (north x), false)]

theorem touches_through (h : (model ℓ b).touches v x) : v ∈ through x := by
  have hc := touches_corner h
  rcases v with ⟨w, i⟩
  cases i <;> rcases hc with rfl | rfl | rfl <;>
    simp [through, third, east, west, south, north]

theorem six_faces (ℓ : Nat) (b : Vertex M) {fs : List (Face M)} (hn : fs.Nodup) :
    (model ℓ b).SixFaces fs := by
  intro x _
  exact total_cover hn _ (through x) fun _ _ h => touches_through h

theorem offset_lt (b x : Fin M) : offset b x < M := by
  unfold offset
  split <;> omega

theorem offset_step (b x : Fin M) :
    offset b (step x) = offset b x + 1 ∨
    (offset b (step x) = 0 ∧ offset b x + 1 = M) := by
  unfold step
  split <;> unfold offset <;> dsimp <;> split <;> split <;> omega

theorem rect_grid (hℓ : ℓ ∣ M) {i : Bool} (h : rect b i x) : grid ℓ b x := by
  apply Or.inr
  rcases h.2 with h3 | h3
  · exact ⟨0, by rw [Nat.zero_mul]; omega⟩
  · obtain ⟨k, hk⟩ := hℓ
    have hd := offset_lt b.2 x.2
    refine ⟨k, ?_⟩
    rw [Nat.mul_comm k, ← hk]
    omega

theorem touches_column (h : (model ℓ b).touches v x) :
    x.1 = v.1.1 ∨ x.1 = step v.1.1 := by
  rcases touches_corner h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · unfold third
    split
    · exact .inl rfl
    · exact .inr rfl

/-- Every incident vertex is in one of two adjacent columns, even on a seam. -/
theorem rectangles_apart (hM : 8 ≤ M) {y : Vertex M}
    (hx : rect b false x) (hy : rect b true y)
    (hfx : (model ℓ b).touches v x) (hfy : (model ℓ b).touches v y) : False := by
  have h0 : offset b.1 x.1 < M / 8 := by simpa [rect] using hx.1.2
  have h1 : M / 2 ≤ offset b.1 y.1 ∧ offset b.1 y.1 < M / 2 + M / 8 := hy.1
  have hs := offset_step b.1 v.1.1
  rcases touches_column hfx with e | e <;> rw [e] at h0 <;>
    rcases touches_column hfy with f | f <;> rw [f] at h1 <;> omega

theorem separated (hM : 8 ≤ M) (hℓ : ℓ ∣ M) (b : Vertex M) : (model ℓ b).Separated := by
  constructor
  · exact fun _ _ => rect_grid hℓ
  · intro v
    by_cases hit : ∃ x, rect b false x ∧ (model ℓ b).touches v x
    · obtain ⟨x, hx, hfx⟩ := hit
      exact ⟨true, fun _ hy hfy => rectangles_apart hM hx hy hfx hfy⟩
    · exact ⟨false, fun x hx hfx => hit ⟨x, hx, hfx⟩⟩

/-! Enumerating both orientations at every horizontal edge. -/

def pairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

private theorem nodup_pairs {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (pairs xs ys).Nodup := by
  unfold pairs List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro x _
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h eq => h (congrArg Prod.snd eq)) hy
  · apply List.Pairwise.imp _ hx
    intro a b hab x hm y hn heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hn
    exact hab (congrArg Prod.fst heq)

private theorem nodup_range (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · simp [Fin.succ_ne_zero]
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h eq => h (Fin.succ_inj.mp eq)) ih

def vertices (M : Nat) : List (Vertex M) := pairs (List.finRange M) (List.finRange M)

def faces (M : Nat) : List (Face M) := pairs (vertices M) [false, true]

theorem vertices_nodup (M : Nat) : (vertices M).Nodup :=
  nodup_pairs (nodup_range M) (nodup_range M)

theorem mem_vertices (x : Vertex M) : x ∈ vertices M := by
  rcases x with ⟨i, j⟩
  simp [vertices, pairs, List.finRange, List.mem_flatMap, List.mem_ofFn]

theorem faces_nodup (M : Nat) : (faces M).Nodup := nodup_pairs (vertices_nodup M) (by simp)

theorem mem_faces (v : Face M) : v ∈ faces M := by
  rcases v with ⟨x, i⟩
  cases i <;> simp [faces, pairs, List.mem_flatMap, mem_vertices]

/-- The full squared indicator bound on the explicit square torus.
No incidence or separation hypothesis remains. -/
theorem repair_bound (hM : 8 ≤ M) (hℓ : ℓ ∣ M) (b : Vertex M) (s : Config (Edge M)) :
    total (faces M) ((model ℓ b).errorAt s) ≤
      18 * ind ((model ℓ b).Z s ∨ (model ℓ b).X s) :=
  Geometry.repair_bound (separated hM hℓ b) (six_faces ℓ b (faces_nodup M)) s

end Torus
end Kagome.Fixed.Projection
