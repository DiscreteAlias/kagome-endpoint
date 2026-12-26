import Kagome.Certificate.Exterior

/-!
The hash grouping and the fast two-sided sums are accelerators for a
literal sum over every ket and every bra. The proof includes the zero
coefficients outside the printed support. No numerical hypothesis is used.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Exterior

theorem group_eq (ys : List Focus) (key : List Token) :
    (bucket ys).getD key [] = ys.filter (fun y => y.outside == key) := by
  induction ys with
  | nil => exact Std.HashMap.getD_empty
  | cons y ys ih =>
    unfold bucket at *
    rw [List.foldr_cons,Std.HashMap.getD_insert,List.filter_cons]
    by_cases h : y.outside = key
    · subst key
      simp [ih]
    · simp [h,ih]

private theorem read_fn {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  rw [getElem!_pos _ _ (by simp),Array.getElem_ofFn]

theorem local_eq (op : Bond) (j k : Fin 64) :
    (tabulate op)[j.val]![k.val]! = localValue op j k := by
  rw [tabulate,read_fn,read_fn]

theorem credit_get (m : Acc) (z d : Pos) (v : Int) :
    (credit m d v).getD z 0 = m.getD z 0 + deposit z d v := by
  by_cases h : v = 0
  · simp [h,credit,deposit]
  by_cases hd : d = z <;> simp [credit,h,Std.HashMap.getD_insert,hd,deposit]

theorem update_get (op : Bond) (m : Acc) (z d : Pos) (v : Int) :
    (update op m d v).getD z 0 = m.getD z 0 + displaced op z d v := by
  cases op <;> simp only [displaced,update,credit_get,Int.add_assoc]

theorem inner_get (op : Bond) (z : Pos) (x : Focus) (ys : List Focus) (m : Acc) :
    (ys.foldl (inner op (tabulate op) x (factor x.outside * x.coeff)) m).getD z 0 =
      m.getD z 0 + (ys.map (pair op z x)).sum := by
  induction ys generalizing m with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,← Int.add_assoc]
    simp only [inner,local_eq,update_get,pair]

theorem sum_filter (op : Bond) (z : Pos) (x : Focus) (ys : List Focus) :
    ((ys.filter (fun y => y.outside == x.outside)).map (pair op z x)).sum =
    (ys.map fun y => if y.outside == x.outside then pair op z x y else 0).sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y.outside = x.outside <;> simp [h,ih]

theorem pass_get (op : Bond) (z : Pos) (xs ys : List Focus) (m : Acc) :
    (pass op xs (bucket ys) m).getD z 0 = m.getD z 0 + bilinear op z xs ys := by
  unfold bilinear pass
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,← Int.add_assoc,takeRow,
      group_eq,inner_get,sum_filter]

private theorem side_get (rs : List Row) (z : Pos) (ss : List Nat) (m : Acc × Acc) :
    let m' := ss.foldl (sideStep rs (bucket (rings rs))) m
    m'.1.getD z 0 = m.1.getD z 0 +
      (ss.map fun s => bilinear (.create s) z (ends s rs) (rings rs)).sum ∧
    m'.2.getD z 0 = m.2.getD z 0 +
      (ss.map fun s => bilinear (.radial s) z (ends s rs) (ends s rs)).sum := by
  induction ss generalizing m with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    have rest := ih (sideStep rs (bucket (rings rs)) m s)
    simp only [sideStep,pass_get,Int.add_assoc] at rest
    exact rest

theorem compute_get (rs : List Row) (z : Pos) :
    (compute rs).1.getD z 0 = kinetic rs z ∧
    (compute rs).2.1.getD z 0 = hopping rs z ∧
    (compute rs).2.2.getD z 0 = density rs z := by
  constructor
  · simp only [compute,pass_get,kinetic,Std.HashMap.getD_empty,Int.zero_add]
  · simpa only [compute,hopping,density,Std.HashMap.getD_empty,Int.zero_add]
      using side_get rs z sides (∅,∅)

theorem agree_get {m : Acc} {ds : Table} {f : Columns → Int} (h : agrees m ds f = true)
    (z : Pos) : m.getD z 0 = expected ds f z := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  cases a : ds.find? (fun e => e.1 == z) with
  | some e =>
    have hz : e.1 = z := eq_of_beq (show (e.1 == z) = true from List.find?_some (p := fun x : Pos × Columns => x.1 == z) a)
    have here := h.2 e (List.mem_of_find?_eq_some a)
    rw [hz] at here
    simpa only [expected,a] using here
  | none =>
    cases b : m[z]? with
    | none => simp only [Std.HashMap.getD_eq_getD_getElem?,b,expected,a,Option.getD_none]
    | some v =>
      have hc := h.1 (z,v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr b)
      rw [Std.HashMap.getD_eq_getD_getElem?,b]
      exact hc

/-- The fast calculation entails a theorem about the full quadratic
double sums for *every integer displacement*, including omitted keys. -/
theorem sound {t : Packed.Tree} {ds : Table} (h : check t ds = true) : Formula t ds := by
  simp only [check,Bool.and_eq_true] at h
  intro z
  obtain ⟨a,b,c⟩ := compute_get (Replay.decoded t) z
  exact ⟨a.symm.trans (agree_get h.1.1 z), b.symm.trans (agree_get h.1.2 z),
    c.symm.trans (agree_get h.2 z)⟩

end Kagome.Certificate.Exterior

