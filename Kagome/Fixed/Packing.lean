import Std

/-!
# Repacking a joint number sector

The input is a list of cells after resolving the joint cell numbers. Entries can
contain arbitrary data, so the selection keeps the identities and costs of the
actual cells. It filters out nonpositive signed excesses and takes the shortest
remaining prefix reaching the target.

The placement below injects full squares and individual hole centres into the
target coordinates, allowing a common offset and leftover strips. It preserves
colour and signed site offsets. The spin and bridge identifications, the joint
number decomposition and the energy of the background are separate steps.
-/

namespace Kagome.Fixed.Packing

universe u v
variable {α : Type u} {R : Type v}

/-- Total signed charge, including deficits. -/
def charge (z : α → Int) (xs : List α) : Int := (xs.map z).sum

@[simp] theorem charge_nil (z : α → Int) : charge z [] = 0 := rfl

@[simp] theorem charge_cons (z : α → Int) (x : α) (xs : List α) :
    charge z (x :: xs) = z x + charge z xs := by
  simp [charge]

theorem charge_snoc (z : α → Int) (xs : List α) (x : α) :
    charge z (xs ++ [x]) = charge z xs + z x := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [ih, Int.add_assoc]

def positives (z : α → Int) (xs : List α) : List α :=
  xs.filter fun x => decide (0 < z x)

theorem mem_positives {z : α → Int} {xs : List α} {x : α} :
    x ∈ positives z xs ↔ x ∈ xs ∧ 0 < z x := by
  simp [positives]

theorem charge_le_positives (z : α → Int) (xs : List α) :
    charge z xs ≤ charge z (positives z xs) := by
  induction xs with
  | nil => simp [positives]
  | cons x xs ih =>
    by_cases hx : 0 < z x <;> simp [positives, hx] at ih ⊢ <;> omega

theorem length_le_charge {z : α → Int} {xs : List α} (h : ∀ x ∈ xs, 0 < z x) :
    (xs.length : Int) ≤ charge z xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, charge_cons]
    omega

/-- On a list of positive cells, stop when adding the current cell first
reaches the outstanding target. The target is positive in all applications. -/
def through (z : α → Int) (target : Int) : List α → List α
  | [] => []
  | x :: xs =>
      if target ≤ z x then [x] else x :: through z (target - z x) xs

/-- Exhibit the crossing cell and its strict predecessor sum. -/
theorem through_spec {z : α → Int} {xs : List α} {target : Int}
    (ht : 0 < target) (hs : target ≤ charge z xs) :
    ∃ pre x post, xs = pre ++ x :: post ∧ through z target xs = pre ++ [x] ∧
      charge z pre < target ∧ target ≤ charge z (pre ++ [x]) := by
  induction xs generalizing target with
  | nil => simp at hs; omega
  | cons x xs ih =>
    rw [charge_cons] at hs
    by_cases hx : target ≤ z x
    · exact ⟨[], x, xs, rfl, by simp [through, hx], ht, by simpa using hx⟩
    · obtain ⟨pre, y, post, he, hc, hpre, hsum⟩ :=
        ih (target := target - z x) (by omega) (by omega)
      refine ⟨x :: pre, y, post, ?_, ?_, ?_, ?_⟩
      · rw [he]; rfl
      · simp [through, hx, hc]
      · rw [charge_cons]; omega
      · rw [List.cons_append, charge_cons]; omega

/-- Filter first, then stop at the first crossing. -/
def choose (z : α → Int) (m : Nat) (xs : List α) : List α :=
  through z m (positives z xs)

/-- Number of background rings to empty. -/
def holes (z : α → Int) (m : Nat) (ys : List α) : Nat :=
  (charge z ys - (m : Int)).toNat

structure Selection (z : α → Int) (m cap : Nat) (xs ys : List α) : Prop where
  sublist : ys.Sublist xs
  positive : ∀ x ∈ ys, 0 < z x
  first : ∃ pre x post, positives z xs = pre ++ x :: post ∧
    ys = pre ++ [x] ∧ charge z pre < (m : Int)
  few : ys.length ≤ m
  reached : (m : Int) ≤ charge z ys
  excess : charge z ys = (m : Int) + (holes z m ys : Int)
  overshoot : holes z m ys < cap

/-- A positive exact target can be reached with at most `m` cells. The last
addition makes the number of holes strictly smaller than the one-cell cap. -/
theorem choose_spec {z : α → Int} {m cap : Nat} {xs : List α}
    (hm : 0 < m) (htotal : charge z xs = (m : Int))
    (hcap : ∀ x ∈ xs, z x ≤ (cap : Int)) :
    Selection z m cap xs (choose z m xs) := by
  have hs : (m : Int) ≤ charge z (positives z xs) :=
    htotal ▸ charge_le_positives z xs
  obtain ⟨pre, x, post, he, hc, hpre, hge⟩ := through_spec (by omega) hs
  have hsub : (pre ++ [x]).Sublist (positives z xs) := by
    apply List.IsPrefix.sublist
    exact ⟨post, by simp [he]⟩
  have hxs : (pre ++ [x]).Sublist xs := hsub.trans List.filter_sublist
  have hp : ∀ y ∈ pre ++ [x], 0 < z y :=
    fun y hy => (mem_positives.mp (hsub.subset hy)).2
  have hlen : (pre.length : Int) ≤ charge z pre :=
    length_le_charge (fun y hy => hp y (List.mem_append_left _ hy))
  have hx := hcap x (hxs.subset (by simp))
  have heq := charge_snoc z pre x
  rw [choose, hc]
  refine ⟨hxs, hp, ⟨pre, x, post, he, rfl, hpre⟩, ?_, hge, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton]; omega
  · unfold holes; omega
  · unfold holes; omega

section Cost

variable [Zero R] [Add R] [LE R] [Std.IsPreorder R]

/-- Dropping cells cannot raise a sum of nonnegative minima. The only
addition laws needed are left identity and monotonicity in both arguments. -/
theorem cost_sublist (cost : α → R)
    (zero_add : ∀ a : R, 0 + a = a)
    (add_le : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d)
    {xs ys : List α} (h : ys.Sublist xs) (hn : ∀ x ∈ xs, 0 ≤ cost x) :
    (ys.map cost).sum ≤ (xs.map cost).sum := by
  induction h with
  | slnil => exact Std.le_refl _
  | cons x _ ih =>
    have ht := ih (fun y hy => hn y (List.mem_cons_of_mem _ hy))
    have hs := add_le (hn x (by simp)) ht
    rw [zero_add] at hs
    simpa only [List.map_cons, List.sum_cons] using hs
  | cons₂ x _ ih =>
    have ht := ih (fun y hy => hn y (List.mem_cons_of_mem _ hy))
    simpa only [List.map_cons, List.sum_cons] using add_le (Std.le_refl (cost x)) ht

end Cost

/-! ## Slot and ring counts -/

/-- Search downwards from an upper bound on the desired square root. -/
private def searchSide (target : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => if target ≤ t * t then searchSide target t else t + 1

private theorem searchSide_spec {target b : Nat} (hb : target ≤ b * b) :
    target ≤ searchSide target b * searchSide target b ∧
    ∀ t, target ≤ t * t → searchSide target b ≤ t := by
  induction b with
  | zero => exact ⟨hb, fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    by_cases h : target ≤ b * b
    · rw [searchSide, if_pos h]
      exact ih h
    · rw [searchSide, if_neg h]
      refine ⟨hb, ?_⟩
      intro t ht
      have htb : ¬t ≤ b := fun hle => h (Nat.le_trans ht (Nat.mul_le_mul hle hle))
      omega

/-- The least integer `t` with `9m ≤ t²`, i.e. the rounded-up `3√m`. -/
def slotSide (m : Nat) : Nat := searchSide (9 * m) (3 * m)

theorem slotSide_spec {m : Nat} (hm : 0 < m) :
    9 * m ≤ slotSide m * slotSide m ∧
    ∀ t, 9 * m ≤ t * t → slotSide m ≤ t := by
  apply searchSide_spec
  rw [Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left 9 (Nat.le_mul_of_pos_left m hm)

theorem slotSide_pos {m : Nat} (hm : 0 < m) : 0 < slotSide m := by
  have h := (slotSide_spec hm).1
  by_cases hs : slotSide m = 0
  · rw [hs, Nat.zero_mul] at h
    omega
  · omega

/-- Round down to a multiple of three so the slots preserve the colour. -/
def cellSide (L t : Nat) : Nat := 3 * (L / (3 * t))

theorem cellSide_compatible (L t : Nat) : 3 ∣ cellSide L t :=
  Nat.dvd_mul_right 3 _

theorem cellSide_fit {L t : Nat} (ht : 0 < t) :
    t * cellSide L t ≤ L ∧ L < t * cellSide L t + 3 * t := by
  have hdiv := Nat.div_add_mod L (3 * t)
  have hmod := Nat.mod_lt L (by omega : 0 < 3 * t)
  rw [cellSide, ← Nat.mul_assoc, Nat.mul_comm t 3]
  omega

/-- This form of the large-side estimate has no rounded division on the right. -/
theorem cellSide_lower {L t : Nat} (ht : 0 < t) (hL : 6 * t ≤ L) :
    L ≤ 2 * (t * cellSide L t) := by
  have h := (cellSide_fit (L := L) ht).2
  omega

def rings (L : Nat) : Nat := L * L / 3

theorem rings_exact {L : Nat} (hL : 3 ∣ L) : rings L * 3 = L * L :=
  Nat.div_mul_cancel (Nat.dvd_mul_right_of_dvd hL L)

theorem slot_capacity {L t : Nat} (ht : 0 < t) :
    t * t * rings (cellSide L t) ≤ rings L := by
  have hf := (cellSide_fit (L := L) ht).1
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  rw [Nat.mul_assoc, rings_exact (cellSide_compatible L t), Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul hf hf

/-- The unoccupied slots alone supply the spare rings. Any remaining strips
of the large square need no holes. -/
theorem spare_capacity {m k t r q : Nat} (hm : 0 < m) (hk : k ≤ m)
    (ht : 9 * m ≤ t * t) (hq : t * t * r ≤ q) :
    8 * r ≤ 8 * m * r ∧ 8 * m * r ≤ (t * t - k) * r ∧
    (t * t - k) * r ≤ q - k * r := by
  refine ⟨Nat.mul_le_mul_right r (by omega), Nat.mul_le_mul_right r (by omega), ?_⟩
  rw [Nat.sub_mul]
  exact Nat.sub_le_sub_right hq _

/-! ## Exact number restoration -/

/-- A cell with occupation `n x` replaces `r` singly occupied rings. Subtract
in the integers so that cells with fewer particles contribute their deficits. -/
def cellCharge (r : Nat) (n : α → Nat) (x : α) : Int := (n x : Int) - (r : Int)

theorem charge_eq_count (r : Nat) (n : α → Nat) (xs : List α) :
    charge (cellCharge r n) xs = ((xs.map n).sum : Int) - (xs.length * r : Nat) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [charge_cons, ih, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    unfold cellCharge
    omega

section Repacking

variable [Zero R] [Add R] [LE R] [Std.IsPreorder R]

/-- A certificate for transplanting the selected list at the level of counts
and sums of cell energies. There are `t²` slots and `q` target rings in total. -/
structure Repacking (m t r q : Nat) (n : α → Nat) (cost : α → R)
    (xs ys : List α) : Prop where
  selection : Selection (cellCharge r n) m (8 * r) xs ys
  cost_le : (ys.map cost).sum ≤ (xs.map cost).sum
  fit : ys.length ≤ t * t
  used : ys.length * r ≤ q
  spare : 8 * m * r ≤ (t * t - ys.length) * r
  spare_le : (t * t - ys.length) * r ≤ q - ys.length * r
  enough : holes (cellCharge r n) m ys < (t * t - ys.length) * r
  restored : (ys.map n).sum + (q - ys.length * r - holes (cellCharge r n) m ys) = q + m

/-- The general counting step works for any array satisfying the two capacity
inequalities. The source number is exact, and the costs are nonnegative. -/
theorem repackIn {m t r q : Nat} {xs : List α} (n : α → Nat) (cost : α → R)
    (zero_add : ∀ a : R, 0 + a = a)
    (add_le : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hm : 0 < m) (ht : 9 * m ≤ t * t) (hq : t * t * r ≤ q)
    (hsector : (xs.map n).sum = xs.length * r + m)
    (hcap : ∀ x ∈ xs, n x ≤ 9 * r) (hn : ∀ x ∈ xs, 0 ≤ cost x) :
    Repacking m t r q n cost xs (choose (cellCharge r n) m xs) := by
  have htotal : charge (cellCharge r n) xs = (m : Int) := by
    rw [charge_eq_count, hsector]; omega
  have hb : ∀ x ∈ xs, cellCharge r n x ≤ ((8 * r : Nat) : Int) := by
    intro x hx
    have := hcap x hx
    unfold cellCharge; omega
  let ys := choose (cellCharge r n) m xs
  have hs : Selection (cellCharge r n) m (8 * r) xs ys := choose_spec hm htotal hb
  have hk := hs.few
  have hfit : ys.length ≤ t * t := by omega
  have hused := Nat.le_trans (Nat.mul_le_mul_right r hfit) hq
  obtain ⟨ha, hspare, hroom⟩ := spare_capacity hm hk ht hq
  have hholes := hs.overshoot
  have he := hs.excess
  rw [charge_eq_count] at he
  change Repacking m t r q n cost xs ys
  refine ⟨hs, cost_sublist cost zero_add add_le hs.sublist hn, hfit, hused,
    hspare, hroom, ?_, ?_⟩ <;> omega

def cellRings (L m : Nat) : Nat := rings (cellSide L (slotSide m))

/-- Plane-to-torus number accounting with the actual rounded slot dimensions.
The target has `rings L` background particles when `3 ∣ L` (see `rings_exact`). -/
theorem repack {L m : Nat} {xs : List α} (n : α → Nat) (cost : α → R)
    (zero_add : ∀ a : R, 0 + a = a)
    (add_le : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hm : 0 < m)
    (hsector : (xs.map n).sum = xs.length * cellRings L m + m)
    (hcap : ∀ x ∈ xs, n x ≤ 9 * cellRings L m) (hn : ∀ x ∈ xs, 0 ≤ cost x) :
    Repacking m (slotSide m) (cellRings L m) (rings L) n cost xs
      (choose (cellCharge (cellRings L m) n) m xs) :=
  repackIn n cost zero_add add_le hm (slotSide_spec hm).1
    (slot_capacity (slotSide_pos hm)) hsector hcap hn

omit [Std.IsPreorder R] in
/-- Given any enumeration of unused rings, take the holes first and put
one background particle on each later ring. Unused slots can be listed before
leftover strips since `Repacking.enough` bounds the holes by the slots alone. -/
theorem Repacking.split_unused {m t r q : Nat} {n : α → Nat} {cost : α → R}
    {xs ys : List α} (h : Repacking m t r q n cost xs ys)
    {ρ : Type u} (unused : List ρ) (hlen : unused.length = q - ys.length * r) :
    let d := holes (cellCharge r n) m ys
    unused.take d ++ unused.drop d = unused ∧ (unused.take d).length = d ∧
      (ys.map n).sum + (unused.drop d).length = q + m := by
  have hd := Nat.le_trans (Nat.le_of_lt h.enough) h.spare_le
  rw [← hlen] at hd
  exact ⟨List.take_append_drop _ _, List.length_take_of_le hd,
    by rw [List.length_drop, hlen]; exact h.restored⟩

end Repacking

/-! ## Positions in a square array -/

section Coordinates

variable {a b n L s t k d : Nat}

/-- Decode an initial segment of a rectangular array, in row-major order. -/
def unpair (h : n ≤ a * b) (i : Fin n) : Fin a × Fin b :=
  let hi := Nat.lt_of_lt_of_le i.isLt h
  let hb := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  (⟨i.val / b, (Nat.div_lt_iff_lt_mul hb).mpr hi⟩, ⟨i.val % b, Nat.mod_lt _ hb⟩)

theorem unpair_injective (h : n ≤ a * b) : Function.Injective (unpair h) := by
  intro i j he
  have hi : b * (unpair h i).1.val + (unpair h i).2.val = i.val :=
    Nat.div_add_mod i.val b
  rw [he] at hi
  exact Fin.ext (hi.symm.trans (Nat.div_add_mod j.val b))

/-- Place adjacent half-open intervals before translating the origin. -/
def linear (h : a * b ≤ n) (p : Fin a × Fin b) : Fin n :=
  ⟨p.1.val * b + p.2.val, by
    have hi := Nat.mul_le_mul_right b p.1.isLt
    rw [Nat.succ_mul] at hi
    omega⟩

theorem linear_injective (h : a * b ≤ n) : Function.Injective (linear h) := by
  intro p q he
  have heq := congrArg Fin.val he
  change p.1.val * b + p.2.val = q.1.val * b + q.2.val at heq
  have hb : 0 < b := by omega
  have hx := congrArg (fun j => j / b) heq
  have hy := congrArg (fun j => j % b) heq
  simp only [Nat.mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt,
    Nat.div_eq_of_lt q.2.isLt, Nat.add_zero] at hx
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt,
    Nat.mod_eq_of_lt q.2.isLt] at hy
  exact Prod.ext (Fin.ext hx) (Fin.ext hy)

theorem unpair_linear (h : n = a * b) (p : Fin a × Fin b) :
    unpair (Nat.le_of_eq h) (linear (Nat.le_of_eq h.symm) p) = p := by
  have hb : 0 < b := by have := p.2.isLt; omega
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [unpair, linear, Nat.mul_comm _ b, Nat.mul_add_div hb,
      Nat.div_eq_of_lt p.2.isLt, Nat.add_zero, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt p.2.isLt]

/-- Reduce a signed displacement modulo the target period. -/
def shift (o : Fin L) (δ : Int) : Fin L :=
  ⟨(((o.val : Int) + δ) % L).toNat, by
    have hp : 0 < (L : Int) := by have := o.isLt; omega
    exact (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr (Int.emod_lt_of_pos _ hp)⟩

theorem shift_val (o : Fin L) (δ : Int) :
    ((shift o δ).val : Int) = ((o.val : Int) + δ) % L :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := o.isLt; omega))

theorem shift_add (o : Fin L) (δ ε : Int) :
    shift (shift o δ) ε = shift o (δ + ε) := by
  apply Fin.ext
  apply Int.natCast_inj.mp
  rw [shift_val, shift_val, shift_val, Int.emod_add_emod, Int.add_assoc]

/-- Canonical offset measured from the common origin, also across a wrap. -/
def relative (o x : Fin L) : Int := ((x.val : Int) - o.val) % L

theorem relative_shift (o x : Fin L) : relative o (shift o x.val) = x.val := by
  rw [relative, shift_val, Int.emod_sub_emod]
  rw [show (o.val : Int) + x.val - o.val = x.val by omega]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem shift_surjective (o x : Fin L) : ∃ u : Fin L, shift o u.val = x := by
  have hp : 0 < (L : Int) := by have := x.isLt; omega
  have hn : 0 ≤ relative o x := Int.emod_nonneg _ (by omega)
  let u : Fin L := ⟨(relative o x).toNat, (Int.toNat_lt hn).mpr (Int.emod_lt_of_pos _ hp)⟩
  have hu : (u.val : Int) = relative o x := Int.toNat_of_nonneg hn
  refine ⟨u, Fin.ext (Int.natCast_inj.mp ?_)⟩
  rw [shift_val, hu, relative, Int.add_emod_emod]
  rw [show (o.val : Int) + (x.val - o.val : Int) = x.val by omega]
  exact Int.emod_eq_of_lt (by omega) (by omega)

def axis (hf : t * s ≤ L) (o : Fin L) (p : Fin t × Fin s) : Fin L :=
  shift o (linear hf p).val

theorem axis_injective (hf : t * s ≤ L) (o : Fin L) :
    Function.Injective (axis hf o) := by
  intro p q he
  have h := congrArg (relative o) he
  rw [axis, axis, relative_shift, relative_shift] at h
  exact linear_injective hf (Fin.ext (Int.natCast_inj.mp h))

/-- The relative coordinate never reaches the leftover strip. -/
theorem axis_inside (hf : t * s ≤ L) (o : Fin L) (p : Fin t × Fin s) :
    relative o (axis hf o p) < ((t * s : Nat) : Int) := by
  rw [axis, relative_shift]
  exact Int.ofNat_lt.mpr (linear (Nat.le_refl (t * s)) p).isLt

theorem axis_mod_three (hf : t * s ≤ L) (hL : 3 ∣ L) (hs : 3 ∣ s)
    (o : Fin L) (p : Fin t × Fin s) :
    ((axis hf o p).val : Int) % 3 = ((o.val : Int) + p.2.val) % 3 := by
  have hm : (linear hf p).val % 3 = p.2.val % 3 := by
    change (p.1.val * s + p.2.val) % 3 = _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hs _),
      Nat.zero_add, Nat.mod_mod]
  have hL' : (3 : Int) ∣ L := Int.ofNat_dvd.mpr hL
  rw [axis, shift_val, Int.emod_emod_of_dvd _ hL']
  omega

theorem axis_step (hf : t * s ≤ L) (o : Fin L) (i : Fin t)
    {x y : Fin s} {δ : Int} (h : (x.val : Int) + δ = y.val) :
    shift (axis hf o (i, x)) δ = axis hf o (i, y) := by
  rw [axis, shift_add, axis]
  congr 1
  simp only [linear, Int.natCast_add]
  omega

abbrev Point (s : Nat) := Fin s × Fin s

def colour (p : Point s) : Int := ((p.1.val : Int) - p.2.val) % 3

/-- A full slot, with coordinates relative to a common, possibly wrapping origin. -/
def slotPoint (hf : t * s ≤ L) (o : Point L) (p : Fin (t * t) × Point s) : Point L :=
  let u := unpair (Nat.le_refl (t * t)) p.1
  (axis hf o.1 (u.1, p.2.1), axis hf o.2 (u.2, p.2.2))

theorem slotPoint_injective (hf : t * s ≤ L) (o : Point L) :
    Function.Injective (slotPoint hf o) := by
  intro p q he
  have hx := axis_injective hf o.1 (congrArg Prod.fst he)
  have hy := axis_injective hf o.2 (congrArg Prod.snd he)
  have hi := congrArg Prod.fst hx
  have hj := congrArg Prod.fst hy
  have hu := congrArg Prod.snd hx
  have hv := congrArg Prod.snd hy
  exact Prod.ext (unpair_injective (Nat.le_refl (t * t)) (Prod.ext hi hj)) (Prod.ext hu hv)

theorem slotPoint_colour (hf : t * s ≤ L) (hL : 3 ∣ L) (hs : 3 ∣ s)
    (o : Point L) (p : Fin (t * t) × Point s) :
    colour (slotPoint hf o p) = (colour o + colour p.2) % 3 := by
  let u := unpair (Nat.le_refl (t * t)) p.1
  have hx := axis_mod_three hf hL hs o.1 (u.1, p.2.1)
  have hy := axis_mod_three hf hL hs o.2 (u.2, p.2.2)
  change colour (axis hf o.1 (u.1, p.2.1), axis hf o.2 (u.2, p.2.2)) = _
  simp only [colour] at hx hy ⊢
  omega

/-- A signed internal displacement in the lift gives exactly the corresponding
torus displacement. The two local endpoints must lie in the same square. -/
theorem slotPoint_step (hf : t * s ≤ L) (o : Point L) (i : Fin (t * t))
    {x y : Point s} {dx dy : Int}
    (hx : (x.1.val : Int) + dx = y.1.val) (hy : (x.2.val : Int) + dy = y.2.val) :
    let u := slotPoint hf o (i, x)
    (shift u.1 dx, shift u.2 dy) = slotPoint hf o (i, y) :=
  Prod.ext (axis_step hf o.1 _ hx) (axis_step hf o.2 _ hy)

/-- Both coordinates precede the leftover strips, measured from the origin. -/
def inArray (t s : Nat) (o p : Point L) : Prop :=
  relative o.1 p.1 < ((t * s : Nat) : Int) ∧ relative o.2 p.2 < ((t * s : Nat) : Int)

theorem slotPoint_inside (hf : t * s ≤ L) (o : Point L) (p : Fin (t * t) × Point s) :
    inArray t s o (slotPoint hf o p) :=
  ⟨axis_inside hf o.1 _, axis_inside hf o.2 _⟩

/-! ## Placing the holes on actual ring centres -/

theorem rings_by_rows (hs : 3 ∣ s) : rings s = s / 3 * s := by
  have heq : s / 3 * s * 3 = s * s := by
    rw [Nat.mul_right_comm, Nat.div_mul_cancel hs]
  rw [rings, ← heq, Nat.mul_div_cancel _ (by decide : 0 < 3)]

/-- For each horizontal coordinate `x`, take the one row congruent to `x`
in each triple of consecutive rows. These centres have local colour zero. -/
def localRing (hs : 3 ∣ s) (j : Fin (rings s)) : Point s :=
  let p := unpair (Nat.le_of_eq (rings_by_rows hs)) j
  (p.2, linear (Nat.div_mul_le_self s 3) (p.1, ⟨p.2.val % 3, Nat.mod_lt _ (by decide)⟩))

theorem localRing_injective (hs : 3 ∣ s) : Function.Injective (localRing hs) := by
  intro i j h
  have hx := congrArg Prod.fst h
  have hy := linear_injective (Nat.div_mul_le_self s 3) (congrArg Prod.snd h)
  have hi := congrArg Prod.fst hy
  exact unpair_injective (Nat.le_of_eq (rings_by_rows hs)) (Prod.ext hi hx)

theorem localRing_colour (hs : 3 ∣ s) (j : Fin (rings s)) : colour (localRing hs j) = 0 := by
  simp only [colour, localRing, linear]
  omega

/-- The local enumeration covers all centres of the reference colour. -/
theorem localRing_iff (hs : 3 ∣ s) (p : Point s) :
    (∃ j, localRing hs j = p) ↔ colour p = 0 := by
  constructor
  · rintro ⟨j, rfl⟩; exact localRing_colour hs j
  · intro hp
    have hy : p.2.val / 3 < s / 3 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
      rw [Nat.div_mul_cancel hs]
      exact p.2.isLt
    let u : Fin (s / 3) × Fin s := (⟨_, hy⟩, p.1)
    refine ⟨linear (Nat.le_of_eq (rings_by_rows hs).symm) u, ?_⟩
    simp only [localRing, unpair_linear (rings_by_rows hs) u]
    refine Prod.ext rfl (Fin.ext ?_)
    change p.2.val / 3 * 3 + p.1.val % 3 = p.2.val
    unfold colour at hp
    omega

/-- Enumerate the target centres at the colour of an arbitrary origin.
This is the one-slot placement of the whole square. -/
def centres (hL : 3 ∣ L) (o : Point L) (j : Fin (rings L)) : Point L :=
  slotPoint (Nat.le_of_eq (Nat.one_mul L)) o (0, localRing hL j)

theorem centres_injective (hL : 3 ∣ L) (o : Point L) :
    Function.Injective (centres hL o) := by
  intro i j he
  have h := slotPoint_injective (Nat.le_of_eq (Nat.one_mul L)) o he
  exact localRing_injective hL (congrArg Prod.snd h)

theorem centres_iff (hL : 3 ∣ L) (o p : Point L) :
    (∃ j, centres hL o j = p) ↔ colour p = colour o := by
  constructor
  · rintro ⟨j, rfl⟩
    simp only [centres, slotPoint_colour _ hL hL, localRing_colour, Int.add_zero]
    exact Int.emod_emod _ _
  · intro hp
    obtain ⟨x, hx⟩ := shift_surjective o.1 p.1
    obtain ⟨y, hy⟩ := shift_surjective o.2 p.2
    have he : slotPoint (Nat.le_of_eq (Nat.one_mul L)) o (0, x, y) = p := by
      simp [slotPoint, unpair, axis, linear, hx, hy]
    have hc := slotPoint_colour (Nat.le_of_eq (Nat.one_mul L)) hL hL o (0, x, y)
    rw [he, hp] at hc
    have hz : colour (x, y) = 0 := by simp only [colour] at hc ⊢; omega
    obtain ⟨j, hj⟩ := (localRing_iff hL (x, y)).mpr hz
    exact ⟨j, by rw [centres, hj, he]⟩

/-- The first `k` slots are reserved for complete cells. Enumerate ring labels
of the remaining slots and allocate distinct labels to the first `d` holes. -/
def holeIndex (hd : d ≤ (t * t - k) * rings s) (j : Fin d) : Fin (t * t) × Fin (rings s) :=
  let p := unpair hd j
  (⟨k + p.1.val, Nat.lt_sub_iff_add_lt'.mp p.1.isLt⟩, p.2)

theorem holeIndex_injective (hd : d ≤ (t * t - k) * rings s) :
    Function.Injective (holeIndex hd) := by
  intro i j h
  have hi := congrArg (fun u => u.1.val) h
  have hj := congrArg Prod.snd h
  exact unpair_injective hd (Prod.ext (Fin.ext (Nat.add_left_cancel hi)) hj)

theorem holeIndex_unused (hd : d ≤ (t * t - k) * rings s) (i : Fin d) :
    k ≤ (holeIndex hd i).1.val := Nat.le_add_right _ _

def cellPoint (hf : t * s ≤ L) (o : Point L) (hk : k ≤ t * t)
    (p : Fin k × Point s) : Point L :=
  slotPoint hf o (p.1.castLE hk, p.2)

def holePoint (hf : t * s ≤ L) (o : Point L) (hs : 3 ∣ s)
    (hd : d ≤ (t * t - k) * rings s) (j : Fin d) : Point L :=
  let p := holeIndex hd j
  slotPoint hf o (p.1, localRing hs p.2)

/-- Coordinate guarantees for combined cell and hole placement, independent
of any spin occupation or Hamiltonian. -/
structure Placement (t s : Nat) (o : Point L)
    (place : Fin k × Point s → Point L) (empty : Fin d → Point L) : Prop where
  cells : Function.Injective place
  holes : Function.Injective empty
  disjoint : ∀ p j, place p ≠ empty j
  cell_colour : ∀ p, colour (place p) = (colour o + colour p.2) % 3
  hole_colour : ∀ j, colour (empty j) = colour o
  cell_inside : ∀ p, inArray t s o (place p)
  hole_inside : ∀ j, inArray t s o (empty j)
  step : ∀ i (x y : Point s) (dx dy : Int),
    (x.1.val : Int) + dx = y.1.val → (x.2.val : Int) + dy = y.2.val →
    (shift (place (i, x)).1 dx, shift (place (i, x)).2 dy) = place (i, y)

theorem place_in_array (hf : t * s ≤ L) (hL : 3 ∣ L) (hs : 3 ∣ s) (o : Point L)
    (hk : k ≤ t * t) (hd : d ≤ (t * t - k) * rings s) :
    Placement t s o (cellPoint hf o hk) (holePoint hf o hs hd) := by
  constructor
  · intro p q he
    have h := slotPoint_injective hf o he
    have hi := congrArg (fun u => u.1.val) h
    have hp := congrArg Prod.snd h
    exact Prod.ext (Fin.ext hi) hp
  · intro i j he
    have h := slotPoint_injective hf o he
    have hi := congrArg Prod.fst h
    have hj := localRing_injective hs (congrArg Prod.snd h)
    exact holeIndex_injective hd (Prod.ext hi hj)
  · intro p j he
    have h := slotPoint_injective hf o he
    have hi : p.1.val = (holeIndex hd j).1.val := congrArg (fun u => u.1.val) h
    have hj := holeIndex_unused hd j
    omega
  · intro p
    exact slotPoint_colour hf hL hs o _
  · intro j
    simp only [holePoint, slotPoint_colour hf hL hs, localRing_colour, Int.add_zero]
    exact Int.emod_emod _ _
  · intro p; exact slotPoint_inside hf o _
  · intro j; exact slotPoint_inside hf o _
  · intro i x y dx dy hx hy
    exact slotPoint_step hf o (i.castLE hk) hx hy

theorem Placement.is_centre {o : Point L} {place : Fin k × Point s → Point L}
    {empty : Fin d → Point L} (h : Placement t s o place empty) (hs : 3 ∣ s)
    (p : Fin k × Point s) :
    colour (place p) = colour o ↔ ∃ j, localRing hs j = p.2 := by
  rw [h.cell_colour, localRing_iff hs]
  unfold colour
  omega

/-- Any certified repacking gives explicit injections of all selected cells
and every hole centre into the corresponding compatible target square. -/
theorem Repacking.placement [Zero R] [Add R] [LE R]
    {m q : Nat} {n : α → Nat} {cost : α → R} {xs ys : List α}
    (h : Repacking m t (rings s) q n cost xs ys)
    (hf : t * s ≤ L) (hL : 3 ∣ L) (hs : 3 ∣ s) (o : Point L) :
    Placement t s o (cellPoint hf o h.fit) (holePoint hf o hs (Nat.le_of_lt h.enough)) :=
  place_in_array hf hL hs o _ _

end Coordinates

/-! ## Checked examples -/

section Examples

-- A deficit, a neutral cell, an exact crossing and an unneeded positive cell.
example : choose (cellCharge 3 id) 5 [1, 4, 3, 4, 6, 5] = [4, 4, 6] ∧
    holes (cellCharge 3 id) 5 [4, 4, 6] = 0 := by decide

-- Here the selection needs all m cells.
example : choose (cellCharge 3 id) 3 [4, 4, 4] = [4, 4, 4] := by decide

-- Seven slots per side leave three unused rows and columns in the target.
example : slotSide 5 = 7 ∧ cellSide 24 (slotSide 5) = 3 := by decide

example : Repacking 5 (slotSide 5) (cellRings 24 5) (rings 24) id id
    [1, 4, 3, 4, 6, 5] [4, 4, 6] :=
  repack (L := 24) id id Nat.zero_add Nat.add_le_add
    (by decide) (by decide) (by decide) (by decide)

-- Maximal possible overshoot 8r - 1, with r = 3 and a one-particle target.
private theorem maximalOvershoot :
    Repacking 1 (slotSide 1) (cellRings 9 1) (rings 9) id (fun n : Nat => (n : Int))
      [27, 0, 0, 0, 0, 0, 0, 0, 1] [27] :=
  repack (L := 9) id (fun n : Nat => (n : Int)) Int.zero_add Int.add_le_add
    (by decide) (by decide) (by decide) (by decide)

example : Placement 3 3 (L := 9) (7, 8)
    (cellPoint (t := 3) (s := 3) (k := 1) (by decide) (7, 8) (by decide))
    (holePoint (t := 3) (s := 3) (k := 1) (d := 23)
      (by decide) (7, 8) (by decide) (by decide)) :=
  maximalOvershoot.placement (by decide) (by decide) (by decide) (7, 8)

-- The common origin wraps around both ways without changing the slot labels.
example : slotPoint (L := 24) (t := 7) (s := 3) (by decide) (23, 1) (0, 2, 0) = (1, 1) ∧
    shift (L := 24) 1 (-2) = 23 := by decide

example : holePoint (L := 24) (t := 7) (s := 3) (k := 3) (d := 1)
    (by decide) (23, 1) (by decide) (by decide) 0 = (23, 10) := by decide

end Examples

end Kagome.Fixed.Packing
