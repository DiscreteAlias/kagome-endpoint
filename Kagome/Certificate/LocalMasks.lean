import Kagome.Certificate.Gram
import Kagome.Certificate.Moment

/-!
The local operators in the occupation basis. All sums are integer matrix
elements between unnormalised states. The coefficient of Δ and the constant
part refer to twice the saturation cost. The two sites on a side are indexed
cyclically, including the edge from site five to site zero.
-/

set_option autoImplicit false

namespace Kagome.Certificate.Local

def nextSite (s : Nat) := (s + 1) % 6
def ends (s : Nat) := [s, nextSite s]
def occupied (m i : Nat) : Bool := (m &&& (1 <<< i)) != 0
def exchanged (m s : Nat) := m ^^^ (1 <<< s) ^^^ (1 <<< nextSite s)
def inserted (m i : Nat) := m ||| (1 <<< i)
def toggled (m i : Nat) := m ^^^ (1 <<< i)

/-- Exchange occurs exactly when the two ring bits differ. -/
def edgeH (ket bra m s : Nat) : Int :=
  if occupied m s != occupied m (nextSite s) then
    basis ket m * basis bra (exchanged m s)
  else 0

def edgeP (ket bra m s : Nat) : Int :=
  if occupied m s && occupied m (nextSite s) then
    2 * (basis ket m * basis bra m)
  else 0

/-- The incoming bridge is occupied. Its flip moves to an empty ring site. -/
def insertH (ket bra m i : Nat) : Int :=
  if occupied m i then 0 else basis ket m * basis bra (inserted m i)

/-- The incoming bridge is empty. A ring flip moves back onto it. -/
def removeH (ket bra m i : Nat) : Int :=
  if occupied m i then basis ket m * basis bra (toggled m i) else 0

def densityP (ket bra m i : Nat) : Int :=
  if occupied m i then 2 * (basis ket m * basis bra m) else 0

def maskH (op : Bond) (ket bra m : Nat) : Int :=
  match op with
  | .cycle => 2 * (pop6 m : Int) * (basis ket m * basis bra m) +
      ((List.range 6).map (edgeH ket bra m)).sum
  | .create s => ((ends s).map (insertH ket bra m)).sum
  | .radial _ => 0

def maskP (op : Bond) (ket bra m : Nat) : Int :=
  match op with
  | .cycle => ((List.range 6).map (edgeP ket bra m)).sum
  | .create _ => 0
  | .radial s => ((ends s).map (densityP ket bra m)).sum

def occupancy (op : Bond) (ket bra : Nat) : Entry :=
  ⟨bra, ((List.range 64).map (maskH op ket bra)).sum,
        ((List.range 64).map (maskP op ket bra)).sum⟩

private theorem sum_zero (xs : List Nat) (f : Nat → Int)
    (hz : ∀ i ∈ xs, f i = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hz
    rw [List.map_cons, List.sum_cons, hz.1, ih hz.2, Int.add_zero]

private theorem mask_zero (op : Bond) (j k m : Nat) (h : basis j m = 0) :
    maskH op j k m = 0 ∧ maskP op j k m = 0 := by
  cases op with
  | cycle =>
    simp only [maskH, maskP, h, Int.zero_mul, Int.mul_zero, Int.zero_add]
    constructor <;> apply sum_zero <;> intros <;> simp [edgeH, edgeP, h]
  | create s =>
    exact ⟨sum_zero _ _ (by intros; simp [insertH, h]), rfl⟩
  | radial s =>
    exact ⟨rfl, sum_zero _ _ (by intros; simp [densityP, h])⟩

private abbrev Acc := MProd Int Int

private def edgeStep (j k m s : Nat) (a : Acc) : Id (ForInStep Acc) := do
  let mut h := a.1
  let mut p := a.2
  let u := basis j m
  let left := occupied m s
  let right := occupied m (nextSite s)
  if left != right then h := h + u * basis k (exchanged m s)
  if left && right then p := p + 2 * (u * basis k m)
  return .yield ⟨h, p⟩

private theorem edge_step (j k m s : Nat) (a : Acc) :
    edgeStep j k m s a = .yield ⟨a.1 + edgeH j k m s, a.2 + edgeP j k m s⟩ := by
  cases hl : occupied m s <;> cases hr : occupied m (nextSite s) <;>
    simp [edgeStep, edgeH, edgeP, hl, hr] <;> rfl

private theorem edge_loop (j k m : Nat) (xs : List Nat) (a : Acc) :
    forIn xs a (edgeStep j k m) = (⟨a.1 + (xs.map (edgeH j k m)).sum,
      a.2 + (xs.map (edgeP j k m)).sum⟩ : Acc) := by
  induction xs generalizing a with
  | nil => simp; rfl
  | cons s xs ih =>
    rw [List.forIn_cons, edge_step]
    change forIn xs (⟨_,_⟩ : Acc) (edgeStep j k m) = _
    rw [ih]
    simp [Int.add_assoc]

private def maskStep (op : Bond) (j k m : Nat) (a : Acc) : Id (ForInStep Acc) := do
  let mut h := a.1
  let mut p := a.2
  let u := basis j m
  if u == 0 then return .yield ⟨h, p⟩
  let uv := u * basis k m
  match op with
  | .cycle =>
    let b ← forIn (List.range 6) (⟨h + 2 * (pop6 m : Int) * uv, p⟩ : Acc) (edgeStep j k m)
    h := b.1
    p := b.2
  | .create s =>
    for i in ends s do
      let bit := 1 <<< i
      if (m &&& bit) == 0 then h := h + u * basis k (m ||| bit)
  | .radial s =>
    for i in ends s do
      if occupied m i then p := p + 2 * uv
  return .yield ⟨h, p⟩

private theorem mask_step (op : Bond) (j k m : Nat) (a : Acc) :
    maskStep op j k m a = .yield ⟨a.1 + maskH op j k m, a.2 + maskP op j k m⟩ := by
  by_cases hu : basis j m = 0
  · obtain ⟨hh, hp⟩ := mask_zero op j k m hu
    simp [maskStep, hu, hh, hp]
    rfl
  cases op with
  | cycle =>
    simp only [maskStep, beq_iff_eq, hu, ↓reduceIte, edge_loop, maskH, maskP,
      ← Int.add_assoc]
    rfl
  | create s =>
    by_cases ha : m &&& (1 <<< s) = 0 <;>
      by_cases hb : m &&& (1 <<< nextSite s) = 0 <;>
      simp [maskStep, hu, ends, insertH, inserted, occupied, maskH, maskP, ha, hb,
        List.forIn_cons, Int.add_assoc] <;> rfl
  | radial s =>
    cases ha : occupied m s <;> cases hb : occupied m (nextSite s) <;>
      simp [maskStep, hu, ends, densityP, maskH, maskP, ha, hb, List.forIn_cons,
        Int.add_assoc] <;> rfl

private theorem mask_loop (op : Bond) (j k : Nat) (xs : List Nat) (a : Acc) :
    forIn xs a (maskStep op j k) = (⟨a.1 + (xs.map (maskH op j k)).sum,
      a.2 + (xs.map (maskP op j k)).sum⟩ : Acc) := by
  induction xs generalizing a with
  | nil => simp; rfl
  | cons m xs ih =>
    rw [List.forIn_cons, mask_step]
    change forIn xs (⟨_,_⟩ : Acc) (maskStep op j k) = _
    rw [ih]
    simp [Int.add_assoc]

theorem matrixElement_eq (op : Bond) (ket bra : Nat) :
    matrixElement op ket bra = occupancy op ket bra := by
  simp only [matrixElement, Std.Range.forIn_eq_forIn_range']
  change (let a : Id Acc := forIn (List.range 64) (⟨0,0⟩ : Acc) (maskStep op ket bra)
          (⟨bra, a.1, a.2⟩ : Entry)) = _
  rw [mask_loop]
  simp [occupancy]


/-- The mask tests use bit zero at site zero. -/
theorem occupied_testBit (m i : Nat) : occupied m i = m.testBit i := by
  have z : m &&& (1 <<< i) = 0 ↔ m.testBit i = false := by
    constructor
    · intro h
      have := congrArg (fun n : Nat => n.testBit i) h
      simpa [Nat.one_shiftLeft, Nat.testBit_two_pow] using this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro t
      by_cases he : i = t
      · subst t
        simp [h]
      · simp [Nat.one_shiftLeft, he]
  apply Bool.eq_iff_iff.mpr
  simp [occupied, z]

/-- All ring bits outside the active side are spectators. -/
theorem exchange_spectator (m s t : Nat) (ht : t ∉ ends s) :
    occupied (exchanged m s) t = occupied m t := by
  simp [ends] at ht
  simp [exchanged, occupied_testBit, Nat.one_shiftLeft,
    Ne.symm ht.1, Ne.symm ht.2]

theorem transfer_spectator (m i t : Nat) (ht : t ≠ i) :
    occupied (inserted m i) t = occupied m t ∧
    occupied (toggled m i) t = occupied m t := by
  simp [inserted, toggled, occupied_testBit, Nat.one_shiftLeft, Ne.symm ht]

theorem ends_lt {s i : Nat} (hs : s < 6) (hi : i ∈ ends s) : i < 6 := by
  simp [ends, nextSite] at hi
  omega

theorem ends_distinct : ∀ s : Fin 6, s.val ≠ nextSite s.val := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem exchange_rule : ∀ (m : Fin 64) (s : Fin 6),
    occupied m s ≠ occupied m (nextSite s) →
    exchanged m s < 64 ∧ pop6 (exchanged m s) = pop6 m ∧
    occupied (exchanged m s) s = occupied m (nextSite s) ∧
    occupied (exchanged m s) (nextSite s) = occupied m s := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem insert_rule : ∀ (m : Fin 64) (i : Fin 6), occupied m i = false →
    inserted m i < 64 ∧ pop6 (inserted m i) = pop6 m + 1 ∧
    occupied (inserted m i) i = true ∧ inserted m i = toggled m i := by decide +kernel

def valid : Bond → Prop
  | .cycle => True
  | .create s | .radial s => s < 6

def flipChange : Bond → Nat
  | .create _ => 1
  | _ => 0

private theorem wrong_charge (op : Bond) (hv : valid op) (j k m : Nat) (hm : m < 64)
    (hne : flips k ≠ flips j + flipChange op) :
    maskH op j k m = 0 ∧ maskP op j k m = 0 := by
  by_cases hj : basis j m = 0
  · exact mask_zero op j k m hj
  have hjm := basis_occupation hj
  have no : ∀ n : Nat, pop6 n = pop6 m + flipChange op → basis k n = 0 := by
    intro n hn
    by_cases hk : basis k n = 0
    · exact hk
    · exact False.elim (hne ((basis_occupation hk).symm.trans (hn.trans (by rw [hjm]))))
  cases op with
  | cycle =>
    have hk := no m rfl
    simp only [maskH, maskP, hk, Int.mul_zero, Int.zero_add]
    constructor <;> apply sum_zero
    · intro s hs
      unfold edgeH
      split
      next diff =>
        have eq := (exchange_rule ⟨m,hm⟩ ⟨s,List.mem_range.mp hs⟩ (bne_iff_ne.mp diff)).2.1
        rw [no _ eq, Int.mul_zero]
      · rfl
    · intros; simp [edgeP, hk]
  | create s =>
    refine ⟨sum_zero _ _ ?_, rfl⟩
    intro i hi
    unfold insertH
    split
    · rfl
    next empty =>
      have eq := (insert_rule ⟨m,hm⟩ ⟨i,ends_lt hv hi⟩ (Bool.not_eq_true _ |>.mp empty)).2.1
      rw [no _ eq, Int.mul_zero]
  | radial s =>
    have hk := no m rfl
    exact ⟨rfl, sum_zero _ _ (by intros; simp [densityP, hk])⟩

/-- A bridge-to-ring hop raises the ring population by one, exactly
compensating for the bridge erased in the caller. The two diagonal types
and all ring exchanges preserve the ring population. -/
theorem charge_selection (op : Bond) (hv : valid op) (j k : Nat)
    (hne : flips k ≠ flips j + flipChange op) :
    matrixElement op j k = ⟨k, 0, 0⟩ := by
  rw [matrixElement_eq, occupancy]
  have hz (m : Nat) (hm : m ∈ List.range 64) := wrong_charge op hv j k m (List.mem_range.mp hm) hne
  rw [sum_zero _ _ (fun m h => (hz m h).1), sum_zero _ _ (fun m h => (hz m h).2)]

/-- Directions in fine coordinates. Bridge labels only store the first
three, with the remaining directions at the other ends. -/
def direction (s : Nat) : Pos := if s < 3 then step s else (step (s - 3)).opposite

private theorem bridge_offsets : ∀ s : Fin 3,
    (step s).fine = (direction s).plus (direction (nextSite s)) ∧
    direction (s.val+3) = (direction s).opposite ∧
    direction (nextSite (s.val+3)) = (direction (nextSite s)).opposite := by decide +kernel

/-- The two endpoints of the fine edge occur in reverse order when seen
from the neighbouring centre on side s + 3. -/
theorem bridge_sides (z : Pos) (s : Fin 3) :
    let other := (z.plus (step s)).fine
    other.plus (direction (s.val+3)) = z.fine.plus (direction (nextSite s)) ∧
    other.plus (direction (nextSite (s.val+3))) = z.fine.plus (direction s) := by
  obtain ⟨offset, left, right⟩ := bridge_offsets s
  have add : (z.plus (step s)).fine = z.fine.plus (step s).fine := by
    simp only [Pos.plus, Pos.fine, Pos.mk.injEq]
    omega
  dsimp only
  rw [add, offset, left, right]
  simp only [Pos.plus, Pos.opposite, Pos.mk.injEq]
  omega

end Kagome.Certificate.Local
