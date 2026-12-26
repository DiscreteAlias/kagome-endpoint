import Kagome.Certificate.ExteriorProof

/-!
Exact formulae on a table without repeated positions imply the executable
checker result. The proof reads the accumulator at every integer position,
including those that the printed table omits.
-/
set_option autoImplicit false

namespace Kagome.Certificate.Exterior

private theorem expected_on {ds : Table} (nd : (ds.map Prod.fst).Nodup)
    (e : Pos × Columns) (he : e ∈ ds) (f : Columns → Int) :
    expected ds f e.1 = f e.2 := by
  induction ds with
  | nil => contradiction
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp he with rfl|he
    · simp [expected]
    · have ne : p.1 ≠ e.1 := by
        intro eq
        exact nd.1 (List.mem_map.mpr ⟨e,he,eq.symm⟩)
      simpa [expected,ne] using ih nd.2 he

private theorem agree_of_get {ds : Table} {m : Acc} {f : Columns → Int}
    (nd : (ds.map Prod.fst).Nodup)
    (h : ∀ z, m.getD z 0 = expected ds f z) : agrees m ds f = true := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨z,v⟩ he
    have got : m[z]? = some v := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp he
    rw [← h,Std.HashMap.getD_eq_getD_getElem?,got]
    rfl
  · exact fun e he => (h e.1).trans (expected_on nd e he f)

theorem Formula.check_true {t : Packed.Tree} {ds : Table} (h : Formula t ds)
    (nd : (ds.map Prod.fst).Nodup) : check t ds = true := by
  simp only [check,Bool.and_eq_true]
  exact ⟨⟨agree_of_get nd (fun z => (compute_get _ z).1.trans (h z).1),
           agree_of_get nd (fun z => (compute_get _ z).2.1.trans (h z).2.1)⟩,
         agree_of_get nd (fun z => (compute_get _ z).2.2.trans (h z).2.2)⟩

theorem check_iff_formula {t : Packed.Tree} {ds : Table} (nd : (ds.map Prod.fst).Nodup) :
    check t ds = true ↔ Formula t ds := ⟨sound,fun h => h.check_true nd⟩

#print axioms check_iff_formula
end Kagome.Certificate.Exterior
