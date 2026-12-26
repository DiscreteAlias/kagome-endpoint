import Kagome.Certificate.FastRead

/-! The signed digit of a grouped calculation is an unrestricted bilinear
form for any chosen operation at any displacement. -/
set_option autoImplicit false
namespace Kagome.Certificate.Fast
open Exterior

def vecSum {α : Type} (xs : List α) (f : α → Nat → Nat) (i : Nat) : Nat :=
  (xs.map fun x => f x i).sum

theorem pull_add (f g : Nat → Nat) (c : Nat) (op : Bond) (z : Pos) :
    pull (fun i => f i + g i) c op z = pull f c op z + pull g c op z := by
  have h (p : Pos) :
      peek (fun i => f i + g i) c p = peek f c p + peek g c p := by
    simp only [peek]
    split <;> omega
  cases op <;> simp only [pull,h] <;> omega

theorem pull_sum {α : Type} {xs : List α} {f : α → Nat → Nat} {g : α → Int}
    {c : Nat} {op : Bond} {z : Pos}
    (zero : vecSum xs f 0 = 0)
    (eq : ∀ x ∈ xs, f x 0 = 0 → pull (f x) c op z = g x) :
    pull (vecSum xs f) c op z = (xs.map g).sum := by
  induction xs with
  | nil => cases op <;> simp [vecSum,pull,peek]
  | cons x xs ih =>
    have step : vecSum (x::xs) f = fun i => f x i + vecSum xs f i := by
      funext i
      simp only [vecSum,List.map_cons,List.sum_cons]
    rw [step] at zero
    change f x 0 + vecSum xs f 0 = 0 at zero
    rw [List.forall_mem_cons] at eq
    rw [step,pull_add,List.map_cons,List.sum_cons,eq.1 (by omega),ih (by omega) eq.2]

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem pairTotal_perm {xs ys : List Nat} (h : xs.Perm ys) :
    pairTotal contrib xs xs = pairTotal contrib ys ys := by
  funext i
  unfold pairTotal
  refine Eq.trans (perm_sum (h.map _)) ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  exact (perm_sum (h.map _))

theorem all_vec (es : List Hit) :
    pairTotal contrib (es.map encode) (es.map encode) =
    vecSum es (fun e => vecSum es fun u => pairVec (encode e) (encode u)) := by
  funext i
  simp only [pairTotal,vecSum,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  unfold pairVec
  split <;> rfl

theorem bilinear_sum {c a b : Nat} {op : Bond} (ch : Channel c a b op)
    (es : List Hit) (ok : ∀ e ∈ es, Fits e) (z : Pos)
    (guard : pairTotal contrib (es.map encode) (es.map encode) 0 = 0) :
    pull (pairTotal contrib (es.map encode) (es.map encode)) c op z =
      bilinear op z (select a es) (select b es) := by
  rw [all_vec] at guard ⊢
  rw [← line_spec]
  apply pull_sum guard
  intro e he eq
  apply pull_sum eq
  intro u hu h
  exact read_pair ch z (ok e he) (ok u hu) h

def digits (p i : Nat) : Nat := (p >>> (128*i)) % 2^128

theorem recover {xs : List Nat} {es : List Hit} {p : Nat}
    (perm : (es.map encode).Perm xs) (hn : xs.length * xs.length < 2^48)
    (h : GoodSum (xs.length * xs.length) p (pairTotal contrib xs xs)) :
    digits p = pairTotal contrib (es.map encode) (es.map encode) := by
  rw [pairTotal_perm perm]
  exact funext (h.get hn)

end Kagome.Certificate.Fast
