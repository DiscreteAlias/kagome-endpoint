import Kagome.Certificate.LocalTables

/-! The executable constructs exactly the occupation-basis tables, for
all 64 input labels and all six sides. No success hypothesis is needed. -/

set_option autoImplicit false

namespace Kagome.Certificate.Local

private def gramStep (j m : Nat) (_ : PUnit) : Except String (ForInStep PUnit) := do
  if basis j m != 0 && pop6 m != flips j then throw "mixed occupation ring"
  if m != j && gram j m != 0 then throw "nonorthogonal ring basis"
  return .yield .unit

private theorem gram_loop (j : Nat) (xs : List Nat) :
    forIn xs .unit (gramStep j) = .ok .unit := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    have first : (basis j m != 0 && pop6 m != flips j) = false := by
      by_cases u : basis j m = 0
      · simp [u]
      · simp [basis_occupation u]
    have second : (m != j && gram j m != 0) = false := by
      by_cases h : j = m
      · simp [h]
      · simp [gram_orthogonal h]
    have hs : gramStep j m .unit = .ok (.yield .unit) := by
      simp only [gramStep, first, second, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [List.forIn_cons, hs]
    exact ih

private def weightStep (j : Nat) (a : Array Int) :
    Except String (ForInStep (Array Int)) := do
  let w := weight j
  if w ≤ 0 then throw "zero ring weight"
  if j == 0 && w != 6 then throw "incorrect crystal norm"
  forIn (List.range 64) PUnit.unit (gramStep j)
  return .yield (a.push w)

private theorem weight_loop (xs : List Nat) (hs : ∀ j ∈ xs, j < 64) (a : Array Int) :
    forIn xs a weightStep = .ok (a ++ (xs.map weight).toArray) := by
  induction xs generalizing a with
  | nil => simp; rfl
  | cons j xs ih =>
    rw [List.forall_mem_cons] at hs
    have pos : ¬ weight j ≤ 0 := Int.not_le.mpr (weight_positive ⟨j,hs.1⟩)
    have crystal : (j == 0 && weight j != 6) = false := by
      by_cases eq : j = 0
      · simp [eq, crystal_weight]
      · simp [eq]
    have step : weightStep j a = .ok (.yield (a.push (weight j))) := by
      simp only [weightStep, pos, crystal, Bool.false_eq_true, ↓reduceIte, gram_loop]
      rfl
    rw [List.forIn_cons, step]
    change forIn xs (a.push (weight j)) weightStep = _
    rw [ih hs.2, List.map_cons, List.toArray_cons, Array.push_eq_append, Array.append_assoc]

private abbrev Blocks := Array (Array (Array Entry))
private abbrev Sides := MProd Blocks Blocks

private def sideStep (s : Nat) (a : Sides) : Except String (ForInStep Sides) := do
  let c ← makeBlock (.create s)
  let p ← makeBlock (.radial s)
  return .yield ⟨a.1.push c, a.2.push p⟩

private theorem side_loop (xs : List Nat) (hs : ∀ s ∈ xs, s < 6) (a : Sides) :
    forIn xs a sideStep = .ok ⟨a.1 ++ (xs.map (fun s => sparseBlock (.create s))).toArray,
      a.2 ++ (xs.map (fun s => sparseBlock (.radial s))).toArray⟩ := by
  induction xs generalizing a with
  | nil => simp; rfl
  | cons s xs ih =>
    rw [List.forall_mem_cons] at hs
    have step : sideStep s a = .ok (.yield ⟨a.1.push (sparseBlock (.create s)),
        a.2.push (sparseBlock (.radial s))⟩) := by
      simp only [sideStep, makeBlock_eq (.create s) hs.1, makeBlock_eq (.radial s) hs.1]
      rfl
    rw [List.forIn_cons, step]
    change forIn xs ⟨a.1.push (sparseBlock (.create s)), a.2.push (sparseBlock (.radial s))⟩
      sideStep = _
    rw [ih hs.2, List.map_cons, List.map_cons, List.toArray_cons (sparseBlock (.create s)),
      List.toArray_cons (sparseBlock (.radial s))]
    simp only [Array.push_eq_append, Array.append_assoc]

def sparseTables : Tables :=
  ⟨((List.range 64).map weight).toArray, sparseBlock .cycle,
    ((List.range 6).map (fun s => sparseBlock (.create s))).toArray,
    ((List.range 6).map (fun s => sparseBlock (.radial s))).toArray⟩

private def tableRun : Except String Tables := do
  let weights ← forIn (List.range 64) #[] weightStep
  let cycles ← makeBlock .cycle
  let sides ← forIn (List.range 6) (⟨#[],#[]⟩ : Sides) sideStep
  return ⟨weights, cycles, sides.1, sides.2⟩

theorem makeTables_eq : makeTables = .ok sparseTables := by
  simp only [makeTables, Std.Range.forIn_eq_forIn_range']
  change tableRun = _
  have w := weight_loop (List.range 64) (fun _ h => List.mem_range.mp h) #[]
  have s := side_loop (List.range 6) (fun _ h => List.mem_range.mp h) ⟨#[],#[]⟩
  simp only [Array.empty_append] at w s
  simp only [tableRun, w, makeBlock_eq .cycle trivial, s]
  rfl

/-- Reads exactly the array used by the transition loop in localTerm. -/
def transitions (t : Tables) (op : Bond) (j : Nat) : Array Entry :=
  match op with
  | .cycle => t.cycles[j]!
  | .create s => t.creations[s]![j]!
  | .radial s => t.radials[s]![j]!

private theorem lookup {α : Type} [Inhabited α] (f : Nat → α) {n i : Nat} (h : i < n) :
    ((List.range n).map f).toArray[i]! = f i := by
  rw [getElem!_pos _ _ (by simpa using h)]
  simp

theorem weights_eq {t : Tables} (run : makeTables = .ok t) (j : Nat) (hj : j < 64) :
    t.weights[j]! = weight j := by
  rw [makeTables_eq] at run
  cases Except.ok.inj run
  exact lookup weight hj

theorem transitions_eq {t : Tables} (run : makeTables = .ok t) (op : Bond) (hv : valid op)
    (j : Nat) (hj : j < 64) : transitions t op j = sparseRow op j := by
  rw [makeTables_eq] at run
  cases Except.ok.inj run
  cases op with
  | cycle => exact lookup (sparseRow .cycle) hj
  | create s =>
    simp only [transitions, sparseTables, lookup (fun i => sparseBlock (.create i))
      (show s < 6 from hv)]
    exact lookup (sparseRow (.create s)) hj
  | radial s =>
    simp only [transitions, sparseTables, lookup (fun i => sparseBlock (.radial i))
      (show s < 6 from hv)]
    exact lookup (sparseRow (.radial s)) hj

end Kagome.Certificate.Local
