import Kagome.Endpoint.TileSumAlign

/-! A bilinear identity for the sum over all ordered pairs of row foci. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Tile
open Finset Certificate
open RingGeometry (key)

open Exterior (Focus)
open scoped Classical
namespace RowSum
variable {α β : Type} {a b : Pos} {rs : List Row} {C : Finset Pos}

def ls (xs : List α) (f : α → ℤ) := (xs.map f).sum

theorem congr {xs : List α} {f g : α → ℤ} (h : ∀ x ∈ xs, f x = g x) :
    ls xs f = ls xs g := congrArg List.sum (List.map_congr_left h)

theorem plus (xs : List α) (f g : α → ℤ) :
    ls xs (fun x => f x + g x) = ls xs f + ls xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [ls,List.map_cons,List.sum_cons] at *; omega

theorem scale (xs : List α) (k : ℤ) (f : α → ℤ) :
    k * ls xs f = ls xs (fun x => k * f x) := by
  induction xs with
  | nil => simp [ls]
  | cons x xs ih => simp only [ls,List.map_cons,List.sum_cons,mul_add,ih] at *

theorem swap (xs : List α) (ys : List β) (f : α → β → ℤ) :
    ls xs (fun x => ls ys (f x)) = ls ys (fun y => ls xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = ls ys (fun _ => 0)
    induction ys <;> simp_all [ls]
  | cons x xs ih =>
    change ls ys (f x) + ls xs (fun x => ls ys (f x)) =
      ls ys (fun y => f x y + ls xs (fun x => f x y))
    rw [plus,ih]

theorem fin (xs : List α) (s : Finset β) (f : β → α → ℤ) :
    (∑ z ∈ s, ls xs (f z)) = ls xs (fun x => ∑ z ∈ s, f z x) := by
  induction xs with
  | nil => simp [ls]
  | cons x xs ih =>
    simp only [ls,List.map_cons,List.sum_cons,sum_add_distrib] at *
    rw [ih]

theorem ite_sum (xs : List α) (p : Prop) [Decidable p] (f : α → ℤ) :
    (if p then ls xs f else 0) = ls xs (fun x => if p then f x else 0) := by
  by_cases h : p
  · simp only [if_pos h]
  · simp only [if_neg h]
    induction xs <;> simp_all [ls]

def bi (xs ys : List Focus) (g : Focus → Focus → ℤ) :=
  ls xs fun x => ls ys (g x)

theorem expand (r q : Pick) (g : Focus → Focus → ℤ)
    (can : ∀ u ∈ rs, Replay.Canonical Local.sparseTables.weights u)
    (ha : Fits C rs a) (hb : Fits C rs b) :
    bi (listFor r rs) (listFor q rs) g =
    ls rs fun u => ls rs fun v => ∑ z ∈ C,
      if picked r (word u a) z then
        ∑ y ∈ C, if picked q (word v b) y then g (focus r u a z) (focus q v b y) else 0
      else 0 := by
  unfold bi
  apply Eq.trans (sum_picks r (fun x => ls (listFor q rs) (g x)) can ha)
  apply congr
  intro u _
  rw [← fin]
  apply sum_congr rfl
  intro z hz
  apply Eq.trans (congrArg (fun k : ℤ => if picked r (word u a) z then k else 0)
    (sum_picks q (g (focus r u a z)) can hb))
  exact ite_sum _ _ _

def kernel (d : Pos) (f : ℕ → ℕ → ℤ) (x y : Focus) :=
  Local.aligned d x y (f x.ring y.ring)

def gate (r q : Pick) (f : ℕ → ℕ → ℤ) (w v : List Token) (z : Pos) : ℤ :=
  if picked r w z ∧ picked q v z ∧ other r w z = other q v z then
    f (label w z) (label v z) else 0

def over (C : Finset Pos) (g : List Token → List Token → Pos → ℤ) (w v : List Token) :=
  ∑ z ∈ C, restGram C w v z * g w v z

theorem collapse (r q : Pick) (f : ℕ → ℕ → ℤ)
    (can : ∀ u ∈ rs, Replay.Canonical Local.sparseTables.weights u)
    (ha : Fits C rs a) (hb : Fits C rs b) :
    6^C.card * bi (listFor r rs) (listFor q rs) (kernel (b.minus a) f) =
    6^6 * rowPairs rs a b (over C (gate r q f)) := by
  rw [expand r q _ can ha hb]
  change _ = 6^6 * ls rs (fun u => ls rs fun v => u.coeff * v.coeff *
    over C (gate r q f) (word u a) (word v b))
  rw [scale,scale]
  apply congr
  intro u mu
  rw [scale,scale]
  apply congr
  intro v mv
  rw [over,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro z hz
  by_cases hu : picked r (word u a) z
  · rw [if_pos hu,sum_eq_single_of_mem z hz]
    · by_cases hv : picked q (word v b) z
      · rw [if_pos hv,kernel,aligned_same r q (can u mu) (can v mv)
          (ha u mu).1 (hb v mv).1 hz,focus_label,focus_label]
        simp only [gate,hu,hv,true_and]
      · simp [gate,hv]
    · intro y _ ne
      split
      · exact aligned_diff r q u v a b ne _
      · rfl
  · simp [gate,hu]


theorem plus_bi (xs ys : List Focus) (f g : Focus → Focus → ℤ) :
    bi xs ys (fun x y => f x y + g y x) = bi xs ys f + bi ys xs g := by
  unfold bi
  simp only [plus]
  rw [swap xs ys (fun x y => g y x)]

theorem plus_pairs (rs : List Row) (a b : Pos)
    (F G : List Token → List Token → ℤ) :
    rowPairs rs a b F + rowPairs rs a b G =
      rowPairs rs a b (fun w v => F w v + G w v) := by
  change ls rs (fun u => ls rs fun v => u.coeff * v.coeff * F (word u a) (word v b)) +
         ls rs (fun u => ls rs fun v => u.coeff * v.coeff * G (word u a) (word v b)) =
         ls rs (fun u => ls rs fun v => u.coeff * v.coeff *
            (F (word u a) (word v b) + G (word u a) (word v b)))
  simp only [mul_add,plus]

theorem sum_pairs (rs : List Row) (a b : Pos)
    (F : Fin 6 → List Token → List Token → ℤ) :
    (∑ i : Fin 6, rowPairs rs a b (F i)) =
      rowPairs rs a b (fun w v => ∑ i : Fin 6, F i w v) := by
  change (∑ i : Fin 6, ls rs (fun u => ls rs fun v => u.coeff * v.coeff *
            F i (word u a) (word v b))) =
         ls rs (fun u => ls rs fun v => u.coeff * v.coeff *
            ∑ i : Fin 6, F i (word u a) (word v b))
  simp only [fin,mul_sum]

theorem sixsum (f : ℕ → ℤ) :
    ((List.range 6).map f).sum = ∑ i : Fin 6, f i.val := by
  rw [Fin.sum_univ_eq_sum_range,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem combine {P : ℕ → ℤ} {f : List Token → List Token → Pos → Fin 6 → ℤ}
    {a b : Pos} {rs : List Row} {C : Finset Pos}
    (each : ∀ i : Fin 6, (6:ℤ)^C.card * P i =
      6^6 * rowPairs rs a b (over C (fun w v z => f w v z i))) :
    6^C.card * ((List.range 6).map P).sum =
      6^6 * rowPairs rs a b (totalPair C f) := by
  rw [sixsum,mul_sum]
  simp only [each]
  rw [← mul_sum,sum_pairs]
  have e : (fun w v => ∑ i : Fin 6, over C (fun w v z => f w v z i) w v) = totalPair C f := by
    funext w v
    unfold totalPair over
    rw [sum_comm]
  rw [e]

end RowSum

end Kagome.Endpoint.Tile
