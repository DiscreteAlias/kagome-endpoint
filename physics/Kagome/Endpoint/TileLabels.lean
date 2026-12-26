import Kagome.Endpoint.FromRows

/-! Ring labels and occupied bridges of translated sparse words. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Tile
open Finset Certificate

def word (u : Row) (a : Pos) : List Token := (translate a u.tokens).toList

def label (w : List Token) (z : Pos) : ℕ :=
  ((w.find? (Exterior.atRing z)).map Token.label).getD 0

def bridges (w : List Token) : Finset (Pos × Fin 3) :=
  (w.toFinset.image Token.pos ×ˢ univ).filter
    (fun b => (⟨b.1,64+b.2.val⟩ : Token) ∈ w)

def Good (w : List Token) : Prop :=
  (∀ t ∈ w, 1 ≤ t.label ∧ t.label ≤ 66) ∧ w.Pairwise Replay.ordered

theorem mem_bridges {w : List Token} {b : Pos × Fin 3} :
    b ∈ bridges w ↔ (⟨b.1,64+b.2.val⟩ : Token) ∈ w := by
  rw [bridges,mem_filter]
  exact and_iff_right_of_imp fun h => mem_product.mpr
    ⟨mem_image.mpr ⟨_,List.mem_toFinset.mpr h,rfl⟩,mem_univ _⟩

theorem label_lt (w : List Token) (z : Pos) : label w z < 64 := by
  unfold label
  cases e : w.find? (Exterior.atRing z) with
  | none => exact Nat.zero_lt_succ _
  | some t =>
    have h := List.find?_some e
    simp only [Exterior.atRing,Token.isRing,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2

variable {u v : Row} {a b : Pos} {C : Finset Pos} {t : Token} {w : List Token}

theorem good_word (hu : Replay.Canonical Local.sparseTables.weights u) : Good (word u a) := by
  obtain ⟨_,_,_,_,valid,ord,_⟩ := hu
  rw [word,translate,Array.toList_map]
  constructor
  · intro t h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact (valid x hx).2.2.2
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ ord
  intro x y h
  rcases h with h|⟨he,hl,hg⟩
  · exact .inl ((before_translate x.pos y.pos a).trans h)
  · exact .inr ⟨congrArg (fun z => Pos.plus z a) he,hl,hg⟩

theorem ordered_asymm {s t : Token} (h : Replay.ordered s t) : ¬ Replay.ordered t s := by
  cases s with | mk p m =>
    cases t with | mk q n =>
      cases p
      cases q
      simp only [Replay.ordered,Pos.before,Bool.or_eq_true,Bool.and_eq_true,
        beq_iff_eq,decide_eq_true_eq,Pos.mk.injEq] at *
      omega

theorem ordered_fresh (h : ∀ s ∈ w, Replay.ordered t s) : t ∉ w :=
  fun ht => ordered_asymm (h t ht) (h t ht)

theorem fresh_ring (h : ∀ s ∈ w, Replay.ordered t s) :
    label w t.pos = 0 := by
  have no : w.find? (Exterior.atRing t.pos) = none := by
    apply List.find?_eq_none.mpr
    intro s hs he
    simp only [Exterior.atRing,Token.isRing,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq] at he
    rcases h s hs with earlier|⟨_,_,large⟩
    · simp [Pos.before,he.1] at earlier
    exact (Nat.not_le_of_lt he.2) large
  simp [label,no]

theorem label_cons_hit (w : List Token) (ht : t.label < 64) :
    label (t::w) t.pos = t.label := by
  simp [label,Exterior.atRing,Token.isRing,ht]

theorem label_cons_ne (w : List Token) {z : Pos} (h : z ≠ t.pos) :
    label (t::w) z = label w z := by
  simp [label,Exterior.atRing,Ne.symm h]

theorem label_cons_bridge (w : List Token) (ht : 64 ≤ t.label) :
    label (t::w) = label w := by
  funext z
  simp [label,Exterior.atRing,Token.isRing,Nat.not_lt_of_le ht]

theorem label_of_mem (ord : w.Pairwise Replay.ordered) (h : t ∈ w) (ht : t.label < 64) :
    label w t.pos = t.label := by
  induction w with
  | nil => simp at h
  | cons s w ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp h with rfl|h
    · exact label_cons_hit _ ht
    have ne : t.pos ≠ s.pos := by
      intro e
      rcases head t h with earlier|⟨_,_,large⟩
      · simp [Pos.before,e] at earlier
      exact Nat.not_le_of_lt ht large
    rw [label_cons_ne _ ne]
    exact ih tail h

theorem mem_of_label {z : Pos} (h : label w z ≠ 0) : (⟨z,label w z⟩ : Token) ∈ w := by
  unfold label at *
  cases e : w.find? (Exterior.atRing z) with
  | none => exact False.elim (h (by simp [e]))
  | some x =>
    have hx := List.find?_some e
    have he : x.pos = z := eq_of_beq (Bool.and_eq_true_iff.mp hx).1
    subst z
    exact List.mem_of_find?_eq_some e

theorem label_mem {z : Pos} {j : ℕ} (h : Good w) (hj : 0 < j) (lt : j < 64) :
    (⟨z,j⟩ : Token) ∈ w ↔ label w z = j := by
  refine ⟨fun ht => label_of_mem h.2 ht lt, ?_⟩
  intro eq
  subst j
  exact mem_of_label hj.ne'

theorem ordered_ext {v : List Token} (h : w.Pairwise Replay.ordered)
    (g : v.Pairwise Replay.ordered) (eq : ∀ t, t ∈ w ↔ t ∈ v) : w = v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons x v => exact False.elim (List.not_mem_nil ((eq x).mpr (List.mem_cons_self ..)))
  | cons x w ih =>
    cases v with
    | nil => exact False.elim (List.not_mem_nil ((eq x).mp (List.mem_cons_self ..)))
    | cons y v =>
      obtain ⟨hx,hw⟩ := List.pairwise_cons.mp h
      obtain ⟨hy,hv⟩ := List.pairwise_cons.mp g
      have he : x = y := by
        by_contra ne
        have a := (List.mem_cons.mp ((eq x).mp (List.mem_cons_self ..))).resolve_left ne
        have b := (List.mem_cons.mp ((eq y).mpr (List.mem_cons_self ..))).resolve_left (Ne.symm ne)
        exact ordered_asymm (hx y b) (hy x a)
      subst y
      apply congrArg (List.cons x)
      apply ih hw hv
      intro t
      by_cases ht : t = x
      · subst t
        simp [ordered_fresh hx,ordered_fresh hy]
      simpa only [List.mem_cons,ht,false_or] using eq t

theorem word_subset {v : List Token} (hu : Good w)
    (c : ∀ t ∈ w, t.pos ∈ C) (hl : ∀ z ∈ C, label w z = label v z)
    (hb : bridges w = bridges v) (ht : t ∈ w) : t ∈ v := by
  obtain ⟨lo,hi⟩ := hu.1 t ht
  by_cases h : t.label < 64
  · have q := (hl _ (c t ht)).symm.trans (label_of_mem hu.2 ht h)
    have m := mem_of_label (show label v t.pos ≠ 0 by rw [q]; omega)
    rw [q] at m
    exact m
  let i : Fin 3 := ⟨t.label-64,by omega⟩
  have e : 64+i.val = t.label := by change 64 + (t.label - 64) = _; omega
  have b : (t.pos,i) ∈ bridges w := mem_bridges.mpr (by
    change (⟨t.pos,64+i.val⟩ : Token) ∈ _
    rw [e]; exact ht)
  rw [hb] at b
  have m : (⟨t.pos,64+i.val⟩ : Token) ∈ v := mem_bridges.mp b
  rw [e] at m
  exact m

theorem word_ext {v : List Token} (h : Good w) (g : Good v)
    (c : ∀ t ∈ w, t.pos ∈ C) (d : ∀ t ∈ v, t.pos ∈ C)
    (hl : ∀ z ∈ C, label w z = label v z) (hb : bridges w = bridges v) : w = v := by
  apply ordered_ext h.2 g.2
  intro t
  exact ⟨word_subset h c hl hb,word_subset g d (fun z hz => (hl z hz).symm) hb.symm⟩

theorem word_inj (hu : Replay.Canonical Local.sparseTables.weights u)
    (hv : Replay.Canonical Local.sparseTables.weights v)
    (c : ∀ t ∈ word u a, t.pos ∈ C) (d : ∀ t ∈ word v b, t.pos ∈ C)
    (hl : ∀ z ∈ C, label (word u a) z = label (word v b) z)
    (hb : bridges (word u a) = bridges (word v b)) :
    translate a u.tokens = translate b v.tokens := by
  exact Array.toList_inj.mp (word_ext (good_word hu) (good_word hv) c d hl hb)

end Kagome.Endpoint.Tile
