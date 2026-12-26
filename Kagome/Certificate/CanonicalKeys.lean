import Kagome.Certificate.CanonicalShape
import Kagome.Certificate.Replay

/-!
The upper 104 bits of a checked word are determined by its decoded tokens.
Zero labels cannot hide location bits or introduce holes in the sequence.
The signed amplitude is deliberately excluded from the key.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Packed

def fastKey (w : Nat) := Nat.shiftRight w 21

private def pad : Token := ⟨⟨0,-4⟩,0⟩

private theorem restore {w : Nat} (ok : shape w = true) (xs : List Nat)
    (lt : xs.Pairwise (· < ·)) (small : ∀ i ∈ xs, i < 8) :
    (((xs.map (Replay.token w)).filter (fun t => t.label != 0)).rightpad xs.length pad) =
      xs.map (Replay.token w) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.pairwise_cons] at lt
    by_cases zero : label w i = 0
    · have all : (i :: xs).map (Replay.token w) = List.replicate (i :: xs).length pad := by
        apply List.map_eq_replicate_iff.mpr
        intro j hj
        have le : i ≤ j := by
          rcases List.mem_cons.mp hj with rfl|hj
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (lt.1 _ hj)
        obtain ⟨hz,loc⟩ := shape_padding ok i j le (small _ hj) zero
        simp only [Replay.token,hz,loc]
        rfl
      rw [all, List.filter_replicate, if_neg (by decide : ¬ (pad.label != 0) = true)]
      simp [List.rightpad]
    · have keep : ((Replay.token w i).label != 0) = true := bne_iff_ne.mpr zero
      rw [List.map_cons, List.filter_cons,if_pos keep]
      rw [List.forall_mem_cons] at small
      have rest := ih lt.2 small.2
      simp only [List.rightpad, List.length_cons, Nat.succ_sub_succ_eq_sub, List.cons_append] at *
      exact congrArg (List.cons (Replay.token w i)) rest

private theorem fields_eq {w v : Nat} (hw : shape w = true) (hv : shape v = true)
    (eq : Replay.tokens w = Replay.tokens v) (i : Nat) (hi : i < 8) :
    label w i = label v i ∧ location w i = location v i := by
  have all : (List.range 8).map (Replay.token w) = (List.range 8).map (Replay.token v) := by
    have lim : ∀ j ∈ List.range 8, j < 8 := fun _ h => List.mem_range.mp h
    rw [← restore hw _ List.pairwise_lt_range lim, ← restore hv _ List.pairwise_lt_range lim]
    have e := congrArg Array.toList eq
    simp only [Replay.tokens, List.toList_toArray] at e
    rw [e]
  have same := List.map_eq_map_iff.mp all i (List.mem_range.mpr hi)
  have x := congrArg (fun t : Token => t.pos.x) same
  have y := congrArg (fun t : Token => t.pos.y) same
  refine ⟨congrArg Token.label same, ?_⟩
  simp only [Replay.token] at x y
  omega

private theorem block_lt {w n p : Nat} (h : w ∈ blockWords n p) : w < 2^125 := by
  induction n generalizing p with
  | zero => simp [blockWords] at h
  | succ n ih =>
    rw [blockWords, List.mem_cons] at h
    rcases h with rfl|h
    · exact Nat.lt_succ_of_le (Nat.and_le_right (m:=42535295865117307932921825928971026431))
    · exact ih h

theorem row_lt {w : Nat} {t : Tree} (h : w ∈ t.rows) : w < 2^125 := by
  induction t with
  | leaf b =>
    rw [Tree.rows, Batch.rows, List.mem_append] at h
    rcases h with h|h
    · obtain ⟨_,_,hw⟩ := List.mem_flatMap.mp h
      exact block_lt hw
    · exact block_lt h
  | append a b ha hb =>
    rw [Tree.rows,List.mem_append] at h
    exact h.elim ha hb

private theorem bits {w v a n i : Nat}
    (h : ((w >>> a) &&& (2^n - 1)) = ((v >>> a) &&& (2^n - 1))) (hi : i < n) :
    w.testBit (a + i) = v.testBit (a + i) := by
  have e := congrArg (fun k : Nat => k.testBit i) h
  simpa only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
    decide_eq_true hi,Bool.and_true] using e

theorem fastKey_eq {w v : Nat} (bw : w < 2^125) (bv : v < 2^125)
    (hw : shape w = true) (hv : shape v = true)
    (eq : Replay.tokens w = Replay.tokens v) : fastKey w = fastKey v := by
  change w >>> 21 = v >>> 21
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases size : 104 ≤ k
  · have big : 2^125 ≤ (2:Nat)^(21+k) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bw big),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bv big)]
  obtain ⟨lbl, loc⟩ := fields_eq hw hv eq (k/13) (by omega)
  rcases Nat.lt_or_ge (k%13) 7 with left|right
  · rw [show 21 + k = 21 + 13 * (k/13) + k%13 by omega]
    exact bits (n:=7) lbl left
  · rw [show 21 + k = 28 + 13 * (k/13) + (k%13-7) by omega]
    exact bits (n:=6) loc (by omega)

theorem unique_of_keys {t : Tree} (ok : t.shaped = true)
    (distinct : (t.rows.map fastKey).Nodup) :
    (Replay.decoded t).Pairwise (fun u v => u.tokens ≠ v.tokens) := by
  rw [Replay.decoded, List.pairwise_map]
  rw [List.Nodup, List.pairwise_map] at distinct
  apply List.Pairwise.imp_of_mem _ distinct
  intro w v hw hv ne eq
  exact ne (fastKey_eq (row_lt hw) (row_lt hv) ((treeShape t).mp ok w hw)
    ((treeShape t).mp ok v hv) eq)

end Kagome.Certificate.Packed
