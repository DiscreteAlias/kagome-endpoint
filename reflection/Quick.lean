import QuickBase

/-!
A faster source alignment proof using the same row words and event codes.

An occupied token is stored as its label plus 128 times its anchor code.
The single pass in `collect` returns the first ring label and the complete
ordered spectator code, accounting for both removals. The coefficient and
the spectator weight are recovered directly from the signed word and
the packed mass. The latter uses the exact canonical exterior identity.

The final theorem rewrites the emitted stream before joining alignment
batches. It uses only the canonical-row proof for the original tree.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Kagome.Certificate.Fast.Quick
open Packed Exterior

private def key (u : Token) := u.label + anchorCode u.pos * 128

private theorem key_token (w i : Nat) :
    Nat.add (label w i) (Nat.mul (coord (location w i)) 128) = key (Replay.token w i) := by
  simp only [Nat.add_eq,Nat.mul_eq,show ∀ x y : Nat, Nat.div x y = x / y by intros; rfl,coord,key,Replay.token,anchorCode]
  omega

private theorem take_eq (w i : Nat) (ts : List Token) :
    take w i ((ts.filter (·.label != 0)).map key) =
      (((Replay.token w i) :: ts).filter (·.label != 0)).map key := by
  by_cases h : label w i = 0
  · simp only [take,Bool.cond_eq_ite,Nat.beq_eq,h,↓reduceIte,List.filter_cons,
      show (Replay.token w i).label = label w i by rfl,bne_self_eq_false,
      Bool.false_eq_true]
  · have a : (Replay.token w i).label ≠ 0 := h
    simp only [take,Bool.cond_eq_ite,Nat.beq_eq,h,↓reduceIte,List.filter_cons,
      bne_iff_ne,if_pos a,List.map_cons,key_token]

private theorem words_eq (w : Nat) :
    words w = (Replay.decode w).tokens.toList.map key := by
  simp only [Replay.decode, Replay.tokens, List.toList_toArray, words,
    show List.range 8 = [0,1,2,3,4,5,6,7] by rfl, List.map_cons, List.map_nil,
    ← take_eq]
  rfl

private theorem value_eq (w : Nat) :
    value w = ((Replay.decode w).coeff + 1048576).toNat := by
  simp only [value,Bool.cond_eq_ite,Nat.beq_eq,Replay.decode,amplitude,
    Nat.add_eq,Nat.sub_eq]
  split <;> omega

private theorem valid_key {u : Token} (hu : Replay.validToken u) :
    Nat.mod (key u) 128 = u.label ∧ base (key u) = anchorCode u.pos := by
  unfold Replay.validToken at hu
  change key u % 128 = u.label ∧ key u / 128 = anchorCode u.pos
  unfold key
  omega

private theorem advance_eq {u : Token} (hu : Replay.validToken u) (hb : 64 ≤ u.label) :
    advance (anchorCode u.pos) u.label =
      anchorCode (u.pos.plus (step (u.label - 64))) := by
  unfold Replay.validToken at hu
  have hh : u.label = 64 ∨ u.label = 65 ∨ u.label = 66 := by omega
  rcases hh with h | h | h <;>
    simp [h,advance,Bool.cond_eq_ite,Nat.beq_eq,step,Pos.plus,anchorCode] <;> omega

private theorem here_eq {u : Token} (hu : Replay.validToken u) {z : Pos} (hz : posOK z) :
    Nat.beq (Nat.div (key u) 64) (Nat.mul (anchorCode z) 2) = atRing z u := by
  rw [Bool.eq_iff_iff]
  simp only [Nat.beq_eq,Nat.mul_eq,show ∀ x y : Nat, Nat.div x y = x / y by intros; rfl,key,anchorCode,atRing,
    Bool.and_eq_true,beq_iff_eq,Token.isRing,decide_eq_true_eq,
    show ∀ a b : Pos, a = b ↔ a.x = b.x ∧ a.y = b.y by
      intro a b; cases a; cases b; simp]
  unfold Replay.validToken at hu
  unfold posOK at hz
  omega

private def removeKey : Option Token → Nat
  | none => 0
  | some u => key u

private def Good (r : Option Token) : Prop :=
  ∀ u, r = some u → Replay.validToken u

private theorem remove_eq {u : Token} (hu : Replay.validToken u)
    {r : Option Token} (hr : Good r) :
    Nat.beq (key u) (removeKey r) = (some u == r) := by
  unfold Replay.validToken at hu
  cases r with
  | none =>
    change Nat.beq (key u) 0 = false
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Nat.beq_eq] at h
    unfold key at h
    omega
  | some v =>
    have hv := hr v rfl
    unfold Replay.validToken at hv
    rw [Bool.eq_iff_iff]
    simp only [Nat.beq_eq,removeKey,beq_iff_eq,Option.some.injEq,
      key,anchorCode,show ∀ a b : Token, a = b ↔
          a.pos.x = b.pos.x ∧ a.pos.y = b.pos.y ∧ a.label = b.label by
        rintro ⟨⟨x,y⟩,j⟩ ⟨⟨u,v⟩,l⟩; simp [and_assoc]]
    omega

private theorem translate_eq {u : Token} (hu : Replay.validToken u) {z : Pos} (hz : posOK z) :
    Nat.sub (Nat.add (key u) 34304) (Nat.mul (anchorCode z) 128) =
      tokenCode ⟨u.pos.minus z, u.label⟩ := by
  unfold Replay.validToken at hu
  unfold posOK at hz
  simp only [Nat.sub_eq,Nat.add_eq,Nat.mul_eq,key,anchorCode,tokenCode,Pos.minus]
  omega

private def focusRing (z : Pos) (ts : List Token) : Nat :=
  (match ts.find? (atRing z) with | some u => u.label | none => 0) % 64

private def others (z : Pos) (r : Option Token) (ts : List Token) :=
  ts.filterMap fun u => if atRing z u || some u == r then none
    else some (Token.mk (u.pos.minus z) u.label)

private theorem collect_eq {z : Pos} (hz : posOK z) {r : Option Token} (hr : Good r)
    {ts : List Token} (ht : ∀ u ∈ ts, Replay.validToken u) :
    collect (anchorCode z) (removeKey r) (ts.map key) =
      (focusRing z ts, outsideCode (others z r ts)) := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    rw [List.forall_mem_cons] at ht
    rw [List.map_cons,collect,here_eq ht.1 hz,remove_eq ht.1 hr,ih ht.2]
    have hm : Nat.mod (key u) 64 = u.label % 64 := by change key u % 64 = _; unfold key; omega
    rw [hm,translate_eq ht.1 hz]
    unfold others focusRing
    rw [List.filterMap_cons,List.find?_cons]
    cases a : atRing z u <;> cases b : (some u == r) <;> rfl


private theorem mass_eq {w : Nat}
    (can : Replay.Canonical Local.sparseTables.weights (Replay.decode w))
    (z : Pos) {r : Option Token} (br : Local.bridgeOnly r) :
    let e := exterior (Replay.decode w) z r
    Nat.div (mass w) (wgt e.ring) = (factor e.outside).toNat := by
  let e := exterior (Replay.decode w) z r
  have wt : (wgt e.ring : Int) = weight e.ring := by
    exact (weight_table ⟨e.ring.val, Nat.lt_trans e.ring.isLt (by decide)⟩).trans
      (if_pos e.ring.isLt)
  have eq : (mass w : Int) = weight e.ring * factor e.outside :=
    Local.exterior_mass Local.makeTables_eq can z r br
  have div : ((mass w / wgt e.ring : Nat) : Int) = factor e.outside := by
    rw [Int.natCast_ediv,eq,wt,Int.mul_comm,
      Int.mul_ediv_cancel _ (Int.ne_of_gt (weight_positive e.ring))]
  exact congrArg Int.toNat div

private theorem event_eq {w : Nat}
    (can : Replay.Canonical Local.sparseTables.weights (Replay.decode w))
    {z : Pos} (hz : posOK z) {r : Option Token} (hr : Good r)
    (br : Local.bridgeOnly r) (side : Nat) :
    event w (words w) (anchorCode z) (removeKey r) side =
      encode ⟨side, exterior (Replay.decode w) z r⟩ := by
  have f := collect_eq hz hr can.2.2.2.2.1
  let e := exterior (Replay.decode w) z r
  have g : collect (anchorCode z) (removeKey r) (words w) =
      (e.ring.val, outsideCode e.outside) := (words_eq w).symm ▸ f
  have cf : e.coeff = (Replay.decode w).coeff := rfl
  have anc : e.anchor = z := rfl
  change event w _ _ _ _ = encode ⟨side,e⟩
  have mf : Nat.div (mass w) (wgt e.ring) = (factor e.outside).toNat := mass_eq can z br
  have shift (x : Nat) : Nat.shiftLeft x 64 = x * 18446744073709551616 := by
    change x <<< 64 = _
    rw [Nat.shiftLeft_eq]
  simp only [event,g,Nat.add_eq,Nat.mul_eq,value_eq,mf,encode,cf,anc,shift]
  omega

private theorem scan_eq {w : Nat}
    (can : Replay.Canonical Local.sparseTables.weights (Replay.decode w))
    (ts : List Token) (valid : ∀ t ∈ ts, Replay.validToken t) :
    scan w (words w) (ts.map key) = (ts.flatMap (emit (Replay.decode w))).map encode := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    rw [List.forall_mem_cons] at valid
    obtain ⟨hv,hvs⟩ := valid
    have hz : posOK u.pos := by unfold Replay.validToken at hv; unfold posOK; omega
    have hs := valid_key hv
    rw [List.map_cons,scan,List.flatMap_cons,List.map_append,ih hvs]
    simp only [hs.1,hs.2,Bool.cond_eq_ite,Nat.ble_eq,emit,Token.isRing,decide_eq_true_eq]
    by_cases h : u.label < 64
    · rw [if_pos (by omega),if_pos h]
      have he := event_eq can hz (r:=none) (by simp [Good]) (by simp [Local.bridgeOnly]) 0
      rw [List.map_singleton,List.singleton_append,← he]
      rfl
    · have hb : 64 ≤ u.label := by omega
      have hd : u.label < 67 := by unfold Replay.validToken at hv; omega
      have hp : posOK (u.pos.plus (step (u.label - 64))) := by
        unfold Replay.validToken at hv
        have di : u.label - 64 = 0 ∨ u.label - 64 = 1 ∨ u.label - 64 = 2 := by omega
        rcases di with a|a|a <;> simp [posOK,Pos.plus,a,step] <;> omega
      have hr : Good (some u) := by simp [Good,hv]
      have br : Local.bridgeOnly (some u) := by simp [Local.bridgeOnly,Token.isRing,hb]
      rw [if_neg (by omega),if_neg h,if_pos hd,advance_eq hv hb]
      simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        ← event_eq can hz hr br,← event_eq can hp hr br,removeKey,Nat.sub_eq]

theorem solve_eq {w : Nat}
    (can : Replay.Canonical Local.sparseTables.weights (Replay.decode w)) :
    solve w = codes w := by
  unfold solve
  exact (congrArg (scan w (words w)) (words_eq w)).trans
    (scan_eq can _ can.2.2.2.2.1)

theorem source {t : Tree}
    (valid : ∀ u ∈ Replay.decoded t, Replay.Canonical Local.sparseTables.weights u) :
    t.rows.flatMap codes = t.rows.flatMap solve := by
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro w hw
  exact (solve_eq (valid _ (List.mem_map.mpr ⟨w,hw,rfl⟩))).symm

#print axioms source

end Kagome.Certificate.Fast.Quick
