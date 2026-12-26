import Kagome.Certificate.LocalMasks

/-! The checked transition tables produced by the executable are the sparse
rows of the occupation sums. This includes the exact label order and the
tests for zero matrix elements, charge conservation and crystal decoupling. -/

set_option autoImplicit false

namespace Kagome.Certificate.Local

def present (e : Entry) : Bool := !(e.h == 0 && e.p == 0)

def sparseRow (op : Bond) (j : Nat) : Array Entry :=
  (((List.range 64).map (occupancy op j)).filter present).toArray

def sparseBlock (op : Bond) : Array (Array Entry) :=
  ((List.range 64).map (sparseRow op)).toArray

theorem present_iff (e : Entry) : present e = true ↔ e.h ≠ 0 ∨ e.p ≠ 0 := by
  simp [present]

theorem sparseRow_mem (op : Bond) (j : Nat) (e : Entry) :
    e ∈ sparseRow op j ↔ e.bra < 64 ∧ matrixElement op j e.bra = e ∧
      (e.h ≠ 0 ∨ e.p ≠ 0) := by
  simp only [sparseRow, List.mem_toArray, List.mem_filter, List.mem_map,
    List.mem_range, present_iff, matrixElement_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, nz⟩
    exact ⟨hk, rfl, nz⟩
  · rintro ⟨hk, eq, nz⟩
    exact ⟨⟨e.bra, hk, eq⟩, nz⟩

theorem sparseRow_nodup (op : Bond) (j : Nat) :
    ((sparseRow op j).toList.map Entry.bra).Nodup := by
  have eq : Entry.bra ∘ occupancy op j = id := rfl
  simp only [sparseRow, List.toList_toArray, List.filter_map, List.map_map, eq,
    List.map_id]
  exact List.Pairwise.filter _ List.nodup_range

private theorem crystal_decoupled (op : Bond) (j k : Nat) (hj : j < 64) (hk : k < 64)
    (bad : (op == .cycle && (j == 0 || k == 0)) = true) :
    matrixElement op j k = ⟨k,0,0⟩ := by
  cases op with
  | create _ | radial _ => contradiction
  | cycle =>
    have b : (Bond.cycle == Bond.cycle) = true := rfl
    simp [b] at bad
    rcases bad with rfl | rfl
    · exact (cycle_crystal ⟨k,hk⟩).1
    · exact (cycle_crystal ⟨j,hj⟩).2

private def entryStep (op : Bond) (j k : Nat) (row : Array Entry) :
    Except String (ForInStep (Array Entry)) := do
  let e := matrixElement op j k
  if e.h == 0 && e.p == 0 then return .yield row
  if flips k != flips j + flipChange op then throw "operator changed the total charge"
  if op == .cycle && (j == 0 || k == 0) then throw "cycle couples to the crystal"
  return .yield (row.push e)

private theorem entry_step (op : Bond) (hv : valid op) (j k : Nat)
    (hj : j < 64) (hk : k < 64) (row : Array Entry) :
    entryStep op j k row =
      .ok (.yield (if present (occupancy op j k) then row.push (occupancy op j k) else row)) := by
  rw [← matrixElement_eq]
  by_cases z : ((matrixElement op j k).h == 0 && (matrixElement op j k).p == 0) = true
  · simp only [entryStep, present, z, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rfl
  have charge : flips k = flips j + flipChange op := by
    apply Decidable.byContradiction
    intro h
    rw [charge_selection op hv j k h] at z
    exact z rfl
  have safe : (op == .cycle && (j == 0 || k == 0)) = false := by
    apply (Bool.not_eq_true _).mp
    intro h
    rw [crystal_decoupled op j k hj hk h] at z
    exact z rfl
  have hzero := (Bool.not_eq_true _).mp z
  simp only [entryStep, present, hzero, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
    charge, bne_self_eq_false, safe]
  rfl

private theorem entry_loop (op : Bond) (hv : valid op) (j : Nat) (hj : j < 64)
    (xs : List Nat) (hs : ∀ k ∈ xs, k < 64) (row : Array Entry) :
    forIn xs row (entryStep op j) =
      .ok (row ++ ((xs.map (occupancy op j)).filter present).toArray) := by
  induction xs generalizing row with
  | nil => simp; rfl
  | cons k xs ih =>
    rw [List.forall_mem_cons] at hs
    rw [List.forIn_cons, entry_step op hv j k hj hs.1]
    change forIn xs (if present (occupancy op j k) then row.push (occupancy op j k)
      else row) (entryStep op j) = _
    rw [ih hs.2, List.map_cons, List.filter_cons]
    split
    · rw [List.toArray_cons, Array.push_eq_append, Array.append_assoc]
    · rfl

private def rowStep (op : Bond) (j : Nat) (block : Array (Array Entry)) :
    Except String (ForInStep (Array (Array Entry))) := do
  let row ← forIn (List.range 64) #[] (entryStep op j)
  return .yield (block.push row)

private theorem row_loop (op : Bond) (hv : valid op) (xs : List Nat)
    (hs : ∀ j ∈ xs, j < 64) (block : Array (Array Entry)) :
    forIn xs block (rowStep op) = .ok (block ++ (xs.map (sparseRow op)).toArray) := by
  induction xs generalizing block with
  | nil => simp; rfl
  | cons j xs ih =>
    rw [List.forall_mem_cons] at hs
    rw [List.forIn_cons]
    have step : rowStep op j block = .ok (.yield (block.push (sparseRow op j))) := by
      rw [rowStep, entry_loop op hv j hs.1 _ (fun _ h => List.mem_range.mp h), Array.empty_append]
      rfl
    rw [step]
    change forIn xs (block.push (sparseRow op j)) (rowStep op) = _
    rw [ih hs.2, List.map_cons, List.toArray_cons, Array.push_eq_append, Array.append_assoc]

theorem makeBlock_eq (op : Bond) (hv : valid op) : makeBlock op = .ok (sparseBlock op) := by
  simp only [makeBlock, Std.Range.forIn_eq_forIn_range']
  change (do
    let block ← forIn (List.range 64) #[] (rowStep op)
    pure block) = _
  rw [row_loop op hv _ (fun _ h => List.mem_range.mp h), Array.empty_append]
  rfl

end Kagome.Certificate.Local
