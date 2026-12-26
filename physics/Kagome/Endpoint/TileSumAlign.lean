import Kagome.Endpoint.TileSumIndex
import Kagome.Endpoint.TileLabelsNorm

/-! A spectator word equals the physical assignment away from the selected
ring, with the chosen occupied bridge erased where applicable. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Tile
open Finset Certificate
open RingGeometry (key)

open scoped Classical
variable {rs : List Row} {u v : Row} {a b y z : Pos} {C : Finset Pos}
  {r q : Pick} {w : List Token}

def outside (r : Pick) (w : List Token) (z : Pos) :=
  w.filter fun t => !(Exterior.atRing z t || some t == dropAt r z)

def other (r : Pick) (w : List Token) (z : Pos) :=
  match r with
  | none => bridges w
  | some i => (bridges w).erase (key z i)

theorem at_move (t : Token) (a z : Pos) :
    Exterior.atRing z (Token.move a t) = Exterior.atRing (z.minus a) t := by
  have eq : t.pos.plus a = z ↔ t.pos = z.minus a := by
    cases t with | mk p k =>
      cases p; cases z
      simp only [Pos.plus,Pos.minus,Pos.mk.injEq]
      omega
  apply Bool.eq_iff_iff.mpr
  simp [Exterior.atRing,Token.move,eq,Token.isRing]

theorem drop_move (r : Pick) (t : Token) (a z : Pos) :
    (some (Token.move a t) == dropAt r z) = (some t == dropAt r (z.minus a)) := by
  cases r with
  | none => rfl
  | some i =>
    apply Bool.eq_iff_iff.mpr
    cases t with | mk p k =>
      cases p; cases z
      by_cases lo : i.val < 3 <;>
        simp [Token.move,dropAt,key,lo,Pos.plus,Pos.minus] <;> omega

theorem strip_move (r : Pick) (u : Row) (a z : Pos) :
    (Local.strip u (z.minus a) (dropAt r (z.minus a))).map (Token.move a) =
    outside r (word u a) z := by
  rw [Local.strip,outside,word,translate,Array.toList_map]
  generalize u.tokens.toList = xs
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    rw [List.map_cons,List.filter_cons,List.filter_cons,at_move,drop_move]
    split <;> simp only [List.map_cons,ih]

theorem focus_label (r : Pick) (u : Row) (a z : Pos) :
    (focus r u a z).ring.val = label (word u a) z := by
  have h : label u.tokens.toList (z.minus a) = label (word u a) z := by
    rw [word,translate,Array.toList_map]
    unfold label
    generalize u.tokens.toList = xs
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      rw [List.map_cons,List.find?_cons,List.find?_cons,at_move]
      split
      · rfl
      · exact ih
  rw [← h]
  have lt := label_lt u.tokens.toList (z.minus a)
  unfold label at lt ⊢
  unfold focus Exterior.exterior
  cases eq : u.tokens.toList.find? (Exterior.atRing (z.minus a)) <;> simp [eq] at lt ⊢
  exact lt

theorem good_outside (r : Pick) (z : Pos) (h : Good w) : Good (outside r w z) :=
  ⟨fun t ht => h.1 t (List.mem_filter.mp ht).1,h.2.filter _⟩

theorem outside_label (r : Pick) (w : List Token) (z y : Pos) (ne : y ≠ z) :
    label (outside r w z) y = label w y := by
  have keep (t : Token) (h : Exterior.atRing y t = true) :
      (!(Exterior.atRing z t || some t == dropAt r z)) = true := by
    have hx : t.pos = y ∧ t.isRing = true := by simpa [Exterior.atRing] using h
    have nd : some t ≠ dropAt r z := fun hd =>
      Bool.noConfusion (hx.2.symm.trans (drop_bridge r z t hd.symm))
    simp [Exterior.atRing,hx.1,nd,ne]
  unfold label outside
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [List.filter_cons]
    cases h : Exterior.atRing y t with
    | true => rw [if_pos (keep t h),List.find?_cons_of_pos h,List.find?_cons_of_pos h]
    | false =>
      split <;> simp only [List.find?_cons,h,ih]

theorem bridges_outside (r : Pick) (w : List Token) (z : Pos) :
    bridges (outside r w z) = other r w z := by
  ext b
  rw [mem_bridges,outside,List.mem_filter]
  cases r with
  | none => simp [other,mem_bridges,Exterior.atRing,Token.isRing,dropAt]
  | some i =>
    rw [other,mem_erase,mem_bridges]
    have eq : (⟨b.1,64+b.2.val⟩ : Token) = ⟨(key z i).1,64+(key z i).2.val⟩ ↔ b = key z i := by
      simp [Prod.ext_iff,Fin.ext_iff]
    simp [Exterior.atRing,Token.isRing,dropAt,eq,and_comm]

theorem outside_zero (r : Pick) (w : List Token) (z : Pos) : label (outside r w z) z = 0 := by
  unfold label
  have h : (outside r w z).find? (Exterior.atRing z) = none := by
    apply List.find?_eq_none.mpr
    intro t ht hit
    have keep := (List.mem_filter.mp ht).2
    simp [hit] at keep
  rw [h]; rfl

theorem outside_eq {s : List Token} (r q : Pick) (z : Pos) (h : Good w) (g : Good s)
    (c : ∀ t ∈ w, t.pos ∈ C) (d : ∀ t ∈ s, t.pos ∈ C) :
    outside q s z = outside r w z ↔
      other r w z = other q s z ∧ ∀ y ∈ C.erase z, label w y = label s y := by
  constructor
  · intro e
    refine ⟨by rw [← bridges_outside,← bridges_outside,e],?_⟩
    intro y hy
    have ne := (mem_erase.mp hy).1
    rw [← outside_label r _ z _ ne, ← outside_label q s z _ ne, e]
  · rintro ⟨hb,hl⟩
    symm
    apply word_ext (good_outside r z h) (good_outside q z g)
      (C:=C) (fun t ht => c t (List.mem_filter.mp ht).1)
      (fun t ht => d t (List.mem_filter.mp ht).1)
    · intro y hy
      by_cases ne : y = z
      · subst y; rw [outside_zero,outside_zero]
      · rw [outside_label _ _ _ _ ne,outside_label _ _ _ _ ne]
        exact hl _ (mem_erase.mpr ⟨ne,hy⟩)
    · rw [bridges_outside,bridges_outside,hb]

theorem strip_eq (r q : Pick) (u v : Row) (a b z : Pos) :
    (Local.strip v (z.minus b) (dropAt q (z.minus b))).map (Token.move (b.minus a)) =
      Local.strip u (z.minus a) (dropAt r (z.minus a)) ↔
    outside q (word v b) z = outside r (word u a) z := by
  have map_inj : Function.Injective (Token.move a) := by
    rintro ⟨p,j⟩ ⟨t,k⟩ e
    cases p; cases t
    simp [Token.move,Pos.plus] at e
    simp [e]
  have eq : Token.move a ∘ Token.move (b.minus a) = Token.move b := by
    funext t
    simp [Function.comp,Token.move,Pos.plus,Pos.minus]
    constructor <;> omega
  rw [← strip_move,← strip_move,← (List.map_injective_iff.mpr map_inj).eq_iff,
    List.map_map,eq]

theorem same_scale (r : Pick) (hu : Replay.Canonical Local.sparseTables.weights u)
    (c : ∀ t ∈ word u a, t.pos ∈ C) (hz : z ∈ C) :
    (6:ℤ)^C.card * (u.mass / Local.sparseTables.weights[(focus r u a z).ring.val]!) =
    6^6 * (∏ y ∈ C.erase z, weight (label (word u a) y)) := by
  have hw := Local.weights_eq Local.makeTables_eq _ (focus r u a z).ring.isLt
  obtain ⟨pos,dvd,_⟩ := Local.exterior_scale Local.makeTables_eq hu (z.minus a)
    (dropAt r (z.minus a)) (drop_bridge _ _)
  change 0 < Local.sparseTables.weights[(focus r u a z).ring.val]! at pos
  change u.mass % Local.sparseTables.weights[(focus r u a z).ring.val]! = 0 at dvd
  apply mul_right_cancel₀ pos.ne'
  rw [mul_assoc,Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero dvd),hw,focus_label]
  rw [← norm_product hu c,mul_assoc,prod_erase_mul _ _ hz]

theorem aligned_iff (a b z : Pos) : (z.minus b).plus (b.minus a) = z.minus a := by
  simp [Pos.plus,Pos.minus]

theorem aligned_same (r q : Pick) (hu : Replay.Canonical Local.sparseTables.weights u)
    (hv : Replay.Canonical Local.sparseTables.weights v)
    (c : ∀ t ∈ word u a, t.pos ∈ C) (d : ∀ t ∈ word v b, t.pos ∈ C)
    (hz : z ∈ C) (p : ℤ) :
    6^C.card * Local.aligned (b.minus a) (focus r u a z) (focus q v b z) p =
    6^6 * (u.coeff * v.coeff * (restGram C (word u a) (word v b) z *
      if other r (word u a) z = other q (word v b) z then p else 0)) := by
  rw [focus,focus,Local.aligned_strip Local.makeTables_eq hu _ _ _ _ _ _ (drop_bridge _ _)]
  simp only [aligned_iff,true_and,strip_eq,
    outside_eq r q z (good_word hu) (good_word hv) c d]
  by_cases h : ∀ y ∈ C.erase z, label (word u a) y = label (word v b) y
  · have e : restGram C (word u a) (word v b) z =
        ∏ y ∈ C.erase z, weight (label (word u a) y) := by
      apply prod_congr rfl
      intro y hy
      rw [gram_eq,if_pos (h y hy)]
    by_cases br : other r (word u a) z = other q (word v b) z
    · rw [if_pos ⟨br,h⟩,if_pos br,e]
      simp only [← mul_assoc]
      have sc := same_scale r hu c hz
      unfold focus at sc
      rw [sc]
      ring
    · rw [if_neg (fun hh => br hh.1),if_neg br]
      ring
  · rw [if_neg (fun hh => h hh.2)]
    push_neg at h
    obtain ⟨y,hy,ne⟩ := h
    have e : restGram C (word u a) (word v b) z = 0 :=
      prod_eq_zero hy (gram_orthogonal ne)
    rw [e]
    ring

theorem aligned_diff (r q : Pick) (u v : Row) (a b : Pos) (ne : y ≠ z) (p : ℤ) :
    Local.aligned (b.minus a) (focus r u a z) (focus q v b y) p = 0 := by
  have no : (y.minus b).plus (b.minus a) ≠ z.minus a := by
    rw [aligned_iff]
    cases y; cases z
    simpa [Pos.minus] using ne
  exact if_neg (fun h => no h.1)

end Kagome.Endpoint.Tile
