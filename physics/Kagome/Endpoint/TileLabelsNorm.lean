import Kagome.Endpoint.TileLabels

/-!
Charge and norm on a finite ring domain containing the translated word.
The exterior may contain any number of unchanged crystal rings.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Tile
open Finset Certificate
variable {u : Row} {a : Pos} {C : Finset Pos} {t : Token} {w : List Token}

theorem Good.tail (h : Good (t::w)) : Good w :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp h.2).2⟩

theorem Good.head (h : Good (t::w)) : ∀ x ∈ w, Replay.ordered t x :=
  (List.pairwise_cons.mp h.2).1

theorem bridge_card (h : Good w) :
    (bridges w).card = (w.filter (fun t => decide (64 ≤ t.label))).length := by
  induction w with
  | nil =>
    have emp : bridges [] = ∅ := by ext; simp [mem_bridges]
    simp [emp]
  | cons t w ih =>
    by_cases ht : t.label < 64
    · have e : bridges (t::w) = bridges w := by
        ext b
        rw [mem_bridges,mem_bridges,List.mem_cons]
        have ne : (⟨b.1,64+b.2.val⟩ : Token) ≠ t := by
          intro eq
          have d : 64+b.2.val = t.label := congrArg Token.label eq
          omega
        simp only [ne,false_or]
      simp [e,ih h.tail,Nat.not_le_of_lt ht]
    have hi := (h.1 t (List.mem_cons_self ..)).2
    let i : Fin 3 := ⟨t.label-64,by omega⟩
    have eq : 64+i.val = t.label := by change 64 + (t.label-64) = _; omega
    have e : bridges (t::w) = insert (t.pos,i) (bridges w) := by
      ext b
      rw [mem_insert,mem_bridges,mem_bridges,List.mem_cons]
      have char : (⟨b.1,64+b.2.val⟩ : Token) = t ↔ b = (t.pos,i) := by
        constructor
        · intro g
          exact Prod.ext (congrArg Token.pos g)
            (Fin.ext (Nat.add_left_cancel ((congrArg Token.label g).trans eq.symm)))
        · rintro rfl
          change (⟨t.pos,64+i.val⟩ : Token) = t
          rw [eq]
      rw [char]
    have fresh : (t.pos,i) ∉ bridges w := by
      rw [mem_bridges]
      change (⟨t.pos,64+i.val⟩ : Token) ∉ w
      rw [eq]
      exact ordered_fresh h.head
    rw [e,card_insert_of_notMem fresh,ih h.tail]
    simp [Nat.le_of_not_gt ht]

theorem label_sum (h : Good w) (c : ∀ t ∈ w, t.pos ∈ C) (F : ℕ → ℤ) (h0 : F 0 = 0) :
    (∑ z ∈ C, F (label w z)) =
      (w.map fun x => if x.isRing then F x.label else 0).sum := by
  induction w with
  | nil => simp [label,h0]
  | cons t w ih =>
    have tail := ih h.tail (fun x hx => c x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons,List.sum_cons,← tail]
    by_cases ht : t.label < 64
    · have hm := c t (List.mem_cons_self ..)
      have eq : (∑ z ∈ C.erase t.pos, F (label (t::w) z)) =
          ∑ z ∈ C.erase t.pos, F (label w z) := by
        apply sum_congr rfl
        intro z hz
        rw [label_cons_ne _ (mem_erase.mp hz).1]
      rw [if_pos (show t.isRing = true from decide_eq_true ht),
          ← add_sum_erase _ (fun z => F (label (t::w) z)) hm,
          ← add_sum_erase _ (fun z => F (label w z)) hm,eq,
          label_cons_hit _ ht,fresh_ring h.head,h0,zero_add]
    · simp [label_cons_bridge _ (Nat.le_of_not_gt ht),Token.isRing,ht]

theorem occupation (hu : Replay.Canonical Local.sparseTables.weights u)
    (c : ∀ t ∈ word u a, t.pos ∈ C) :
    (∑ z ∈ C, flips (label (word u a) z)) + (bridges (word u a)).card = C.card + 1 := by
  let G := fun j => (flips j : ℤ) - 1
  have charge (w : List Token) : (w.map Token.charge).sum =
      (w.map (fun x => if x.isRing then G x.label else 0)).sum +
      ((w.filter (fun x => decide (64 ≤ x.label))).length : ℤ) := by
    induction w with
    | nil => simp
    | cons t w ih =>
      by_cases ht : t.label < 64
      · rw [List.map_cons,List.sum_cons,ih]
        simp [Token.charge,Token.isRing,ht,G,Nat.not_le_of_lt ht,add_assoc]
      · rw [List.map_cons,List.sum_cons,ih]
        simp [Token.charge,Token.isRing,ht,Nat.le_of_not_gt ht]
        ring
  have one : ((word u a).map Token.charge).sum = 1 :=
    (charge_translate a u.tokens).trans hu.1
  rw [charge,← bridge_card (good_word hu),
    ← label_sum (good_word hu) c G (by simp [G,flips])] at one
  simp only [G,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum] at one
  omega

def weights : List Token → ℤ
  | [] => 1
  | t::w => if t.isRing then weight t.label * weights w else weights w

theorem weights_fold (w : List Token) (x : ℤ) :
    w.foldl (fun n t => if t.isRing then n * Local.sparseTables.weights[t.label]! else n) x =
      x * weights w := by
  induction w generalizing x with
  | nil => simp [weights]
  | cons t w ih =>
    by_cases ht : t.isRing = true
    · rw [List.foldl_cons,if_pos ht,
          Local.weights_eq Local.makeTables_eq _ (of_decide_eq_true ht),ih,weights,if_pos ht,mul_assoc]
    · rw [List.foldl_cons,if_neg ht,ih,weights,if_neg ht]

theorem label_prod (h : Good w) (c : ∀ t ∈ w, t.pos ∈ C) :
    6 ^ (w.countP Token.isRing) * (∏ z ∈ C, weight (label w z)) =
    6 ^ C.card * weights w := by
  induction w with
  | nil => simp [weights,label,crystal_weight]
  | cons t w ih =>
    have tail := ih h.tail (fun x hx => c x (List.mem_cons_of_mem _ hx))
    by_cases ht : t.label < 64
    · have hm := c t (List.mem_cons_self ..)
      have eq : (∏ z ∈ C.erase t.pos, weight (label (t::w) z)) =
          ∏ z ∈ C.erase t.pos, weight (label w z) := by
        apply prod_congr rfl
        intro z hz
        rw [label_cons_ne _ (mem_erase.mp hz).1]
      have hit : t.isRing = true := decide_eq_true ht
      rw [List.countP_cons,if_pos hit,pow_succ,weights,if_pos hit,
          ← mul_prod_erase _ (fun z => weight (label (t::w) z)) hm,
          eq,label_cons_hit _ ht]
      rw [← mul_prod_erase _ (fun z => weight (label w z)) hm,
          fresh_ring h.head,crystal_weight] at tail
      calc
        _ = weight t.label * (6 ^ (w.countP Token.isRing) *
            (6 * ∏ z ∈ C.erase t.pos, weight (label w z))) := by ring
        _ = _ := by rw [tail]; ring
    · rw [label_cons_bridge _ (Nat.le_of_not_gt ht),List.countP_cons,weights]
      simpa only [Token.isRing,decide_eq_true_eq,ht,if_false,add_zero] using tail

theorem norm_product (hu : Replay.Canonical Local.sparseTables.weights u)
    (c : ∀ t ∈ word u a, t.pos ∈ C) :
    6^6 * (∏ z ∈ C, weight (label (word u a) z)) = 6^C.card * u.mass := by
  have prod := label_prod (good_word hu) c
  obtain ⟨_,_,_,_,_,_,small,eq⟩ := hu
  have count : (word u a).countP Token.isRing = u.tokens.countP Token.isRing := by
    rw [word,Array.countP_toList,translate,Array.countP_map]
    rfl
  have mass : u.mass = 6 ^ (6 - (word u a).countP Token.isRing) * weights (word u a) := by
    rw [eq,← wordMass_translate _ a,wordMass,← Array.foldl_toList,weights_fold,one_mul,
       word,Array.countP_toList]
  rw [mass]
  let n := (word u a).countP Token.isRing
  have e : (6 : ℤ)^6 = 6^(6-n) * 6^n := by rw [← pow_add,Nat.sub_add_cancel (by unfold n; omega)]
  rw [e,mul_assoc,prod]
  ring

end Kagome.Endpoint.Tile
