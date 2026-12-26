import Kagome.Certificate.LocalExterior
import Kagome.Certificate.LocalOperator

/-!
End-to-end local result. A row from the executable table is exactly the
ordered list of nonzero three-site matrix elements in the integer basis.
The radial block subtracts the ring contribution and the one copy of the
bridge diagonal assigned to that end. The latter is counted globally.
-/

set_option autoImplicit false

namespace Kagome.Certificate.Local

/-- Assemble each of the three local operators directly from the triangle
matrix. Its occupation representation is identified with the lowering
Gram form and density operator by triangle_operator. -/
def triangleEntry (op : Bond) (j k : Nat) : Entry :=
  match op with
  | .cycle =>
    ⟨k, ((List.range 6).map (fun s => triangle kinetic s j k false false)).sum,
        ((List.range 6).map (fun s => triangle density s j k false false)).sum⟩
  | .create s =>
    ⟨k, triangle kinetic s j k true false, triangle density s j k true false⟩
  | .radial s =>
    ⟨k, triangle kinetic s j k true true - triangle kinetic s j k false false - gram j k,
        triangle density s j k true true - triangle density s j k false false⟩

private theorem sums_zero (xs : List Nat) : (xs.map (fun _ => (0 : Int))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, Int.add_zero]

/-- The executable matrix calculation agrees entry by entry with the
triangle representation. Both constant and anisotropy columns are included. -/
theorem matrixElement_triangle (op : Bond) (hv : valid op) (j k : Nat) :
    matrixElement op j k = triangleEntry op j k := by
  have rebuild : matrixElement op j k =
      ⟨k, (matrixElement op j k).h, (matrixElement op j k).p⟩ := by
    rw [matrixElement_eq]
    rfl
  rw [rebuild]
  cases op with
  | cycle =>
    rw [triangleEntry, (cycle_sides j k).1, (cycle_sides j k).2]
    congr 1
    · apply congrArg List.sum
      apply List.map_congr_left
      intro s hs
      exact (triangle_empty ⟨s,List.mem_range.mp hs⟩ j k).1.symm
    · apply congrArg List.sum
      apply List.map_congr_left
      intro s hs
      exact (triangle_empty ⟨s,List.mem_range.mp hs⟩ j k).2.symm
  | create s =>
    have p : (matrixElement (.create s) j k).p = 0 := by
      rw [matrixElement_eq]
      exact sums_zero (List.range 64)
    rw [triangleEntry, (triangle_create ⟨s,hv⟩ j k).1, (triangle_create ⟨s,hv⟩ j k).2, p]
  | radial s =>
    have h : (matrixElement (.radial s) j k).h = 0 := by
      rw [matrixElement_eq]
      exact sums_zero (List.range 64)
    obtain ⟨a,b⟩ := triangle_occupied ⟨s,hv⟩ j k
    obtain ⟨c,d⟩ := triangle_empty ⟨s,hv⟩ j k
    dsimp only at a b c d
    rw [triangleEntry,a,b,c,d,h]
    congr 1 <;> omega

theorem transitions_triangle {t : Tables} (run : makeTables = .ok t)
    (op : Bond) (hv : valid op) (j : Fin 64) :
    (transitions t op j).toList =
      ((List.range 64).map (triangleEntry op j)).filter present := by
  have eq : occupancy op j = triangleEntry op j := by
    funext k
    exact (matrixElement_eq op j k).symm.trans (matrixElement_triangle op hv j k)
  rw [transitions_eq run op hv _ j.isLt, sparseRow, List.toList_toArray, eq]

/-- All table validations succeed. No row can skip or duplicate a nonzero
bra. The arrays are in increasing bra order by construction. -/
theorem makeTables_triangle :
    makeTables = .ok sparseTables ∧
    ∀ op : Bond, valid op → ∀ j : Fin 64,
      (transitions sparseTables op j).toList =
        ((List.range 64).map (triangleEntry op j)).filter present ∧
      ((transitions sparseTables op j).toList.map Entry.bra).Nodup := by
  refine ⟨makeTables_eq, ?_⟩
  intro op hv j
  refine ⟨transitions_triangle makeTables_eq op hv j, ?_⟩
  rw [transitions_eq makeTables_eq op hv _ j.isLt]
  exact sparseRow_nodup op j

end Kagome.Certificate.Local
