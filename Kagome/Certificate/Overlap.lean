import Kagome.Certificate.Contraction

/-!
Multiplicity of planar displacements in a finite square packet.
The input to the energy identity is an arbitrary list of displacement
columns, including the list `r.shifts.toList` of a contraction result.
-/

set_option autoImplicit false

namespace Kagome.Certificate.Packet

def onAxis (n : Nat) (i : Int) : Bool := decide (0 ≤ i ∧ i < (n : Int))

def inside (n : Nat) (a : Pos) : Bool := onAxis n a.x && onAxis n a.y

private def grid (xs ys : List Nat) : List Pos :=
  xs.flatMap (fun x : Nat => ys.map (fun y : Nat => ⟨x, y⟩))

/-- All integer pairs in [0,n) × [0,n), ordered by the first coordinate. -/
def anchors (n : Nat) : List Pos := grid (List.range n) (List.range n)

theorem mem_anchors (n : Nat) (a : Pos) : a ∈ anchors n ↔ inside n a = true := by
  cases a with
  | mk x y =>
    simp only [anchors, grid, List.mem_flatMap, List.mem_range, List.mem_map,
      Pos.mk.injEq, inside, onAxis, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, j, hj, hx, hy⟩
      omega
    · intro h
      exact ⟨x.toNat, by omega, y.toNat, by omega, by omega, by omega⟩

theorem anchors_nodup (n : Nat) : (anchors n).Nodup := by
  unfold anchors grid List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro x _
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro y z h eq
    have hz := congrArg Pos.y eq
    exact h (Int.ofNat_inj.mp hz)
  · apply List.Pairwise.imp _ List.nodup_range
    intro x y h p hp q hq eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    have hz := congrArg Pos.x eq
    exact h (Int.ofNat_inj.mp hz)

private theorem count_left (n k : Nat) :
    ((List.range n).filter (fun i => decide (i < k))).length = min n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < k <;> simp [h] <;> omega

private theorem count_right (n k : Nat) :
    ((List.range n).filter (fun i => decide (k ≤ i))).length = n - k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : k ≤ n <;> simp [h] <;> omega

/-- The interval count is clipped at zero, including when |d| ≥ n. -/
theorem interval_count (n : Nat) (d : Int) :
    ((List.range n).filter (fun i : Nat => onAxis n (i + d))).length = n - d.natAbs := by
  by_cases sign : 0 ≤ d
  · have eq : (List.range n).filter (fun i : Nat => onAxis n (i + d)) =
        (List.range n).filter (fun i => decide (i < n - d.natAbs)) := by
      apply List.filter_congr
      intro i hi
      apply Bool.eq_iff_iff.mpr
      simp only [onAxis, decide_eq_true_eq]
      omega
    rw [eq, count_left, Nat.min_eq_right (Nat.sub_le ..)]
  · have eq : (List.range n).filter (fun i : Nat => onAxis n (i + d)) =
        (List.range n).filter (fun i => decide (d.natAbs ≤ i)) := by
      apply List.filter_congr
      intro i hi
      have ilt := List.mem_range.mp hi
      apply Bool.eq_iff_iff.mpr
      simp only [onAxis, decide_eq_true_eq]
      omega
    rw [eq, count_right]

private theorem grid_count (n : Nat) (z : Pos) (xs ys : List Nat) :
    ((grid xs ys).filter (fun a => inside n (a.plus z))).length =
      (xs.filter (fun x : Nat => onAxis n (x + z.x))).length *
      (ys.filter (fun y : Nat => onAxis n (y + z.y))).length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    have hgrid : grid (x :: xs) ys = ys.map (fun y : Nat => ⟨x, y⟩) ++ grid xs ys :=
      List.flatMap_cons
    rw [hgrid, List.filter_append, List.length_append, ih, List.filter_map, List.length_map]
    by_cases h : onAxis n (x + z.x) = true
    · simp [Function.comp_def, inside, Pos.plus, h, Nat.add_mul, Nat.add_comm]
    · simp [Function.comp_def, inside, Pos.plus, h]

/-- Each admissible starting point produces one ordered pair of packet
positions separated by z. Natural subtraction implements the positive part. -/
theorem square_count (n : Nat) (z : Pos) :
    ((anchors n).filter (fun a => inside n (a.plus z))).length =
      (n - z.x.natAbs) * (n - z.y.natAbs) := by
  rw [anchors, grid_count, interval_count, interval_count]

theorem anchor_count (n : Nat) : (anchors n).length = n * n := by
  have keep : (anchors n).filter (fun a => inside n (a.plus .origin)) = anchors n := by
    apply List.filter_eq_self.mpr
    intro a ha
    simpa [Pos.plus, Pos.origin] using (mem_anchors n a).mp ha
  have h := square_count n .origin
  rw [keep] at h
  simpa [Pos.origin] using h

private theorem sum_split {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_indicator {α : Type} (xs : List α) (p : α → Bool) (v : Int) :
    (xs.map (fun x => if p x then v else 0)).sum =
      ((xs.filter p).length : Int) * v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : p x = true
    · simp [h, Int.add_mul, Int.add_comm]
    · simp [h]

/-- A diagonal contribution of D per representative gives n²D. -/
theorem square_norm (n : Nat) (D : Int) :
    ((anchors n).map (fun _ => D)).sum = D * n * n := by
  have h := sum_indicator (anchors n) (fun _ => true) D
  have keep : (anchors n).filter (fun _ => true) = anchors n :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [keep, anchor_count] at h
  simpa [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h

/-- First sum all displacements still in the packet for each starting
anchor, then sum over the anchors. Any integer-valued choice of column
is allowed, including `Columns.h`, `Columns.p`, or their sum. -/
def translatedSum (f : Columns → Int) (n : Nat) (ds : List (Pos × Columns)) : Int :=
  ((anchors n).map (fun a =>
    (ds.map (fun e => if inside n (a.plus e.1) then f e.2 else 0)).sum)).sum

private theorem translatedSum_cons (f : Columns → Int) (n : Nat)
    (e : Pos × Columns) (ds : List (Pos × Columns)) :
    translatedSum f n (e :: ds) =
      (((n - e.1.x.natAbs) * (n - e.1.y.natAbs) : Nat) : Int) * f e.2 +
        translatedSum f n ds := by
  unfold translatedSum
  simp only [List.map_cons, List.sum_cons]
  rw [sum_split (anchors n) (fun a => if inside n (a.plus e.1) then f e.2 else 0)]
  rw [sum_indicator (anchors n) (fun a => inside n (a.plus e.1)) (f e.2), square_count]

/-- Exact clipped multiplicities, including packets smaller than the
displacements. The list may contain repeated shifts. -/
theorem packet_sum (f : Columns → Int) (n : Nat) (ds : List (Pos × Columns)) :
    translatedSum f n ds =
      (ds.map (fun e =>
        (((n - e.1.x.natAbs) * (n - e.1.y.natAbs) : Nat) : Int) * f e.2)).sum := by
  induction ds with
  | nil => simp [translatedSum, square_norm]
  | cons e ds ih => rw [translatedSum_cons, ih, List.map_cons, List.sum_cons]

def total (f : Columns → Int) (ds : List (Pos × Columns)) : Int :=
  (ds.map (fun e => f e.2)).sum

def linear (f : Columns → Int) (ds : List (Pos × Columns)) : Int :=
  (ds.map (fun e => -(((e.1.x.natAbs + e.1.y.natAbs : Nat) : Int) * f e.2))).sum

def constant (f : Columns → Int) (ds : List (Pos × Columns)) : Int :=
  (ds.map (fun e => ((e.1.x.natAbs * e.1.y.natAbs : Nat) : Int) * f e.2)).sum

private theorem expand_term (n x y : Nat) (v : Int) (hx : x ≤ n) (hy : y ≤ n) :
    (((n - x) * (n - y) : Nat) : Int) * v =
      v * n * n + (-(((x + y : Nat) : Int) * v)) * n + ((x * y : Nat) : Int) * v := by
  simp only [Int.natCast_mul, Int.ofNat_sub hx, Int.ofNat_sub hy, Int.natCast_add,
    Int.sub_mul, Int.mul_sub, Int.add_mul, Int.neg_mul]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega

/-- For n at least the largest absolute coordinate, the displacement sum
is the quadratic polynomial used by the checker. Equality at the boundary
is allowed, where one of the multiplicities is zero. -/
theorem packet_polynomial (f : Columns → Int) (n : Nat) (ds : List (Pos × Columns))
    (bound : ∀ e ∈ ds, e.1.x.natAbs ≤ n ∧ e.1.y.natAbs ≤ n) :
    translatedSum f n ds = total f ds * n * n + linear f ds * n + constant f ds := by
  induction ds with
  | nil => simp [packet_sum, total, linear, constant]
  | cons e ds ih =>
    obtain ⟨hx, hy⟩ := bound e (List.mem_cons_self ..)
    rw [translatedSum_cons, expand_term _ _ _ _ hx hy, ih (fun u hu =>
      bound u (List.mem_cons_of_mem _ hu))]
    simp only [total, linear, constant, List.map_cons, List.sum_cons, Int.add_mul]
    omega

/-- The sum of the transverse and density columns at Δ = 1. -/
def heisenberg (c : Columns) : Int := c.h + c.p

/-- These equations relate the fields of a successful result to its list
of displacements. They are proved below from the actual summary loop. -/
def ColumnsAgree (r : Result) : Prop :=
  r.H0 = total Columns.h r.shifts.toList ∧
  r.P = total Columns.p r.shifts.toList ∧
  r.linear = linear heisenberg r.shifts.toList ∧
  r.constant = constant heisenberg r.shifts.toList ∧
  ∀ e ∈ r.shifts.toList, e.1.x.natAbs ≤ r.shiftRadius ∧ e.1.y.natAbs ≤ r.shiftRadius

-- The tuple generated by Lean's do elaborator for the mutable fields of
-- `summarize`, in order constant, h, linear, p, radius.
private abbrev Acc := MProd Int (MProd Int (MProd Int (MProd Int Nat)))

private def advance (e : Pos × Columns) (a : Acc) : Acc :=
  ⟨a.1 + ↑(e.1.x.natAbs * e.1.y.natAbs) * heisenberg e.2, a.2.1 + e.2.h,
   a.2.2.1 - ↑(e.1.x.natAbs + e.1.y.natAbs) * heisenberg e.2,
   a.2.2.2.1 + e.2.p, max a.2.2.2.2 (max e.1.x.natAbs e.1.y.natAbs)⟩

private def update (l : Ledger) (e : Pos × Columns) (a : Acc) : Except String (ForInStep Acc) :=
  if l.shifts[e.1.opposite]? != some e.2 then .error "broken translation conjugacy"
  else .ok (.yield (advance e a))

private theorem binds {α β : Type} {u : Except String α} {f : α → Except String β} {r : β}
    (h : (u >>= f) = .ok r) : ∃ x, u = .ok x ∧ f x = .ok r := by
  cases u with
  | error _ => contradiction
  | ok x => exact ⟨x, rfl, h⟩

private theorem loop_spec (l : Ledger) (ds : List (Pos × Columns)) (a b : Acc)
    (run : forIn ds a (update l) = .ok b) :
    b.2.1 = a.2.1 + total Columns.h ds ∧
    b.2.2.2.1 = a.2.2.2.1 + total Columns.p ds ∧
    b.2.2.1 = a.2.2.1 + linear heisenberg ds ∧
    b.1 = a.1 + constant heisenberg ds ∧
    a.2.2.2.2 ≤ b.2.2.2.2 ∧
    ∀ e ∈ ds, e.1.x.natAbs ≤ b.2.2.2.2 ∧ e.1.y.natAbs ≤ b.2.2.2.2 := by
  induction ds generalizing a with
  | nil =>
    have eq : a = b := Except.ok.inj run
    subst b
    simp [total, linear, constant]
  | cons e ds ih =>
    rw [List.forIn_cons] at run
    unfold update at run
    split at run
    · contradiction
    · change forIn ds (advance e a) (update l) = .ok b at run
      obtain ⟨hh, hp, hl, hc, hr, hb⟩ := ih _ run
      simp only [advance, Nat.max_le] at hh hp hl hc hr
      refine ⟨?_, ?_, ?_, ?_, hr.1, ?_⟩
      · simp only [total, List.map_cons, List.sum_cons, ← Int.add_assoc]
        exact hh
      · simp only [total, List.map_cons, List.sum_cons, ← Int.add_assoc]
        exact hp
      · simp only [linear, List.map_cons, List.sum_cons, ← Int.add_assoc,
          ← Int.sub_eq_add_neg]
        exact hl
      · simp only [constant, List.map_cons, List.sum_cons, ← Int.add_assoc]
        exact hc
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | htail
        · exact hr.2
        · exact hb u htail

theorem summarize_spec {count : Nat} {s : Support} {D : Int} {l : Ledger} {r : Result}
    (h : summarize count s D l = .ok r) : ColumnsAgree r := by
  unfold summarize at h
  simp only [← Array.forIn_toList] at h
  obtain ⟨a, loop, result⟩ := binds h
  let shifts := l.shifts.toArray.qsort (fun a b => a.1.before b.1)
  change forIn shifts.toList ⟨0,0,0,0,0⟩ (update l) = .ok a at loop
  obtain ⟨hh, hp, hl, hc, _, hb⟩ := loop_spec l _ _ _ loop
  split at result
  · contradiction
  · have hr := Except.ok.inj result
    subst r
    simp only [Int.zero_add] at hh hp hl hc
    exact ⟨hh, hp, hl, hc, hb⟩

theorem verified_columns {lines : Array String} {r : Result}
    (h : verify lines = .ok r) : ColumnsAgree r := by
  unfold verify at h
  obtain ⟨_, _, checked⟩ := binds h
  obtain ⟨_, _, contracted⟩ := binds checked
  unfold contract at contracted
  obtain ⟨acc, _, summarized⟩ := binds contracted
  cases acc
  exact summarize_spec summarized

/-- A successful call of the compiled checker's pure entry point produces
the packet polynomial of its own displacement table. This implication
assumes success and makes no claim about the physical origin of the table. -/
theorem verified_packet {lines : Array String} {r : Result}
    (h : verify lines = .ok r) (n : Nat) (hn : r.shiftRadius ≤ n) :
    translatedSum heisenberg n r.shifts.toList =
      (r.H0 + r.P) * n * n + r.linear * n + r.constant := by
  obtain ⟨hh, hp, hl, hc, hb⟩ := verified_columns h
  have bound : ∀ e ∈ r.shifts.toList, e.1.x.natAbs ≤ n ∧ e.1.y.natAbs ≤ n := by
    intro e he
    exact ⟨Nat.le_trans (hb e he).1 hn, Nat.le_trans (hb e he).2 hn⟩
  have splitTotal : total heisenberg r.shifts.toList = r.H0 + r.P := by
    rw [hh, hp]
    exact sum_split r.shifts.toList (fun e => e.2.h) (fun e => e.2.p)
  rw [packet_polynomial _ _ _ bound, splitTotal, hl, hc]

private theorem summary_inputs {count : Nat} {s : Support} {D : Int} {l : Ledger} {r : Result}
    (h : summarize count s D l = .ok r) : r.count = count ∧ r.D = D := by
  unfold summarize at h
  simp only [← Array.forIn_toList] at h
  obtain ⟨_, _, result⟩ := binds h
  split at result
  · contradiction
  · have hr := Except.ok.inj result
    subst r
    exact ⟨rfl, rfl⟩

private def normStep (t : Tables) (index : Index) (row : Row) (a : MProd Int Ledger) :
    Except String (ForInStep (MProd Int Ledger)) := do
  let l ← contractRow t index row a.2
  return .yield ⟨a.1 + row.norm, l⟩

private theorem norm_loop (t : Tables) (index : Index) (rows : List Row) (a b : MProd Int Ledger)
    (run : forIn rows a (normStep t index) = .ok b) :
    b.1 = a.1 + (rows.map Row.norm).sum := by
  induction rows generalizing a with
  | nil =>
    have eq : a = b := Except.ok.inj run
    subst b
    simp
  | cons row rows ih =>
    rw [List.forIn_cons] at run
    obtain ⟨st, step, tail⟩ := binds run
    unfold normStep at step
    obtain ⟨l, _, success⟩ := binds step
    have he := Except.ok.inj success
    subst st
    change forIn rows ⟨a.1 + row.norm, l⟩ (normStep t index) = .ok b at tail
    rw [ih _ tail, List.map_cons, List.sum_cons, ← Int.add_assoc]

theorem contract_norm {t : Tables} {w : Witness} {r : Result} (h : contract t w = .ok r) :
    r.count = w.rows.size ∧ r.D = (w.rows.toList.map Row.norm).sum := by
  unfold contract at h
  simp only [← Array.forIn_toList] at h
  obtain ⟨⟨D, l⟩, loop, summarized⟩ := binds h
  change forIn w.rows.toList ⟨0, {}⟩ (normStep t w.index) = .ok ⟨D, l⟩ at loop
  obtain ⟨count, norm⟩ := summary_inputs summarized
  refine ⟨count, norm.trans ?_⟩
  simpa using norm_loop _ _ _ _ _ loop

/-- The successful checker returns the norm sum and count of the very rows
that its parser loaded. This does not assume a particular file format. -/
theorem verified_norm {lines : Array String} {r : Result} (h : verify lines = .ok r) :
    ∃ (t : Tables) (w : Witness), makeTables = .ok t ∧ load t.weights lines = .ok w ∧
      r.count = w.rows.size ∧ r.D = (w.rows.toList.map Row.norm).sum := by
  unfold verify at h
  obtain ⟨t, ht, checked⟩ := binds h
  obtain ⟨w, hw, contracted⟩ := binds checked
  exact ⟨t, w, ht, hw, contract_norm contracted⟩

end Kagome.Certificate.Packet
