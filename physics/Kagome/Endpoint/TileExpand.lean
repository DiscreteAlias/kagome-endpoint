import Kagome.Endpoint.TilePacket
/-!
Expand a physical quadratic form into the two finite sums used by the
certificate. Additivity in both variables suffices because all coefficients
are integers. This works for the sesquilinear Gram form as well.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
noncomputable section
namespace Kagome.Endpoint.Tile
open Spin Finset Variational Certificate
open Plateau (Spins)
open RingGeometry
open scoped Classical ComplexConjugate

open Certificate.Packet

structure Bi (F : PatchState → PatchState → ℂ) : Prop where
  left : ∀ p q r, F (p+q) r = F p r + F q r
  right : ∀ p q r, F p (q+r) = F p q + F p r

theorem bi_bra (S : Conf) : Bi (localBra S) := by
  constructor <;> intro p q r <;>
    simp only [localBra,Pi.add_apply,map_add,add_mul,mul_add,sum_add_distrib]

def allPairs (rs : List Row) (k : ℕ) (f : List Token → List Token → ℤ) : ℤ :=
  ((anchors k).map (fun a => ((anchors k).map fun b => rowPairs rs a b f).sum)).sum

private theorem map_over {α : Type} (f : PatchState → ℂ)
    (add : ∀ p q, f (p+q) = f p + f q) (xs : List α) (g : α → PatchState) :
    f (xs.map g).sum = (xs.map (fun x => f (g x))).sum := by
  induction xs with
  | nil =>
    have h := add 0 0
    rw [zero_add] at h
    exact (add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← h,add_zero]))
  | cons a xs ih => rw [List.map_cons,List.sum_cons,add,ih,List.map_cons,List.sum_cons]

private theorem int_over (f : PatchState → ℂ) (add : ∀ p q, f (p+q) = f p + f q)
    (c : ℤ) (p : PatchState) : f (c • p) = (c : ℂ) * f p := by
  let F := AddMonoidHom.mk' f add
  change F (c • p) = (c : ℂ) * F p
  rw [map_zsmul,zsmul_eq_mul]

theorem expand {C : Finset Pos} {rs : List Row} {k : ℕ} {F : PatchState → PatchState → ℂ}
    (h : Bi F) (f : List Token → List Token → ℤ)
    (he : ∀ w ∈ words rs k, ∀ v ∈ words rs k, F (vector C w) (vector C v) = (f w v : ℂ)) :
    F (packet C rs k) (packet C rs k) = (allPairs rs k f : ℂ) := by
  let layer := fun a => (rs.map fun u => u.coeff • vector C (word u a)).sum
  let X := ((anchors k).map layer).sum
  have l {α : Type} (x) := map_over (α:=α) (fun p => F p x) (fun p q => h.left p q x)
  dsimp only at l
  have r {α : Type} (x) := map_over (α:=α) (F x) (h.right x)
  have mleft (x) := int_over (fun p => F p x) (fun p q => h.left p q x)
  dsimp only at mleft
  have mright (x) := int_over (F x) (h.right x)
  change F X X = _
  unfold allPairs
  rw [show F X X = _ from l X (anchors k) layer,Int.cast_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  dsimp only [Function.comp_apply]
  rw [show F (layer a) X = _ from r _ _ layer,Int.cast_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  dsimp only [Function.comp_apply,rowPairs]
  unfold layer
  rw [l _ rs _,Int.cast_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  dsimp only [Function.comp_apply]
  rw [r _ rs _, Int.cast_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  dsimp only [Function.comp_apply]
  rw [mleft,mright,he _ (in_words ha hu) _ (in_words hb hv),Int.cast_mul,Int.cast_mul,mul_assoc]

def scale (C : Finset Pos) : ℝ := (6:ℝ)^C.card / 6^6

theorem scale_pos (C : Finset Pos) : 0 < scale C := by unfold scale; positivity

private theorem ls_mul {α : Type} (x : ℤ) (l : List α) (f : α → ℤ) :
    x * (l.map f).sum = (l.map fun a => x*f a).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons,List.sum_cons,mul_add,ih,List.map_cons,List.sum_cons]

theorem aggregate (rs : List Row) (k : ℕ) (C : Finset Pos)
    (L : Pos → Pos → ℤ) (f : List Token → List Token → ℤ)
    (hw : ∀ a ∈ anchors k, ∀ b ∈ anchors k, (6:ℤ)^C.card * L a b = 6^6 * rowPairs rs a b f) :
    (allPairs rs k f : ℝ) = scale C *
      (((anchors k).map fun a => ((anchors k).map (L a)).sum).sum : ℤ) := by
  have eq : (6:ℤ)^C.card * ((anchors k).map fun a => ((anchors k).map (L a)).sum).sum =
      6^6 * allPairs rs k f := by
    rw [allPairs,ls_mul,ls_mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    rw [ls_mul,ls_mul]
    exact congrArg List.sum (List.map_congr_left (hw a ha))
  unfold scale
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm _ ((6:ℝ)^6)]
  exact_mod_cast eq.symm

end Kagome.Endpoint.Tile
