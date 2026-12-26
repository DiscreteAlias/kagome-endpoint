import Kagome.Certificate.CanonicalShape
import Kagome.Certificate.Replay
import Kagome.Certificate.Semantics
import Kagome.Certificate.LocalBuild

/-!
The legal-label and charge proofs suffice for the charge, ring count
and Gram product of Replay.Canonical. The shape check adds only the
coefficient, coordinate and order constraints.
-/
set_option autoImplicit false

namespace Kagome.Certificate.Packed

private def visible (ts : List Token) : List Token := ts.filter (fun t => t.label != 0)

private theorem charge_read (ts : List Token) (h : ∀ t ∈ ts, t.label ≤ 66) :
    ((visible ts).map Token.charge).sum =
      (((ts.map Token.label).filter isChanged).map (fun j => (flips j : Int) - 1)).sum +
      ((ts.map Token.label).filter isBridge).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.forall_mem_cons] at h
    have rest := ih h.2
    by_cases hz : t.label = 0
    · simpa [visible,hz,isChanged,isBridge] using rest
    have pos : 0 < t.label := by omega
    by_cases hr : t.label < 64
    · have hb : ¬ 64 ≤ t.label := by omega
      simp [visible, Token.charge, Token.isRing, hz, pos, hr, hb, isChanged, isBridge] at rest ⊢
      omega
    · have hb : 64 ≤ t.label := by omega
      simp [visible, Token.charge, Token.isRing, hz, pos, hr, hb, h.1, isChanged, isBridge] at rest ⊢
      omega

private theorem count_read (ts : List Token) :
    (visible ts).countP Token.isRing = ((ts.map Token.label).filter isChanged).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases hz : t.label = 0
    · simpa [visible, hz, isChanged] using ih
    have pos : 0 < t.label := by omega
    by_cases hr : t.label < 64 <;>
      simp [visible, Token.isRing, hz, pos, hr, isChanged] at ih ⊢ <;> omega

private theorem mass_read (ts : List Token) (a : Int) :
    (visible ts).foldl
      (fun v t => if t.isRing then v * Local.sparseTables.weights[t.label]! else v) a =
      a * weightProduct ((ts.map Token.label).filter isChanged) := by
  induction ts generalizing a with
  | nil => simp [visible,weightProduct]
  | cons t ts ih =>
    by_cases hz : t.label = 0
    · simpa [visible,hz,isChanged] using ih a
    have pos : 0 < t.label := by omega
    by_cases hr : t.label < 64
    · have weight_eq := Local.weights_eq Local.makeTables_eq t.label hr
      simp [visible,Token.isRing,weightProduct] at ih
      simp [visible, Token.isRing, hz, pos, hr, isChanged, weightProduct, weight_eq, ih, Int.mul_assoc]
    · simpa [visible, Token.isRing, hz, pos, hr, isChanged] using ih a

private def raw (w : Nat) := (List.range 8).map (Replay.token w)

private theorem raw_labels (w : Nat) : (raw w).map Token.label = labels w := rfl

private theorem packed_read {w : Nat} (legal : score w ≤ 5) :
    totalCharge (Replay.tokens w) = excess w ∧
    (Replay.tokens w).countP Token.isRing = (changed w).length ∧
    wordMass Local.sparseTables.weights (Replay.tokens w) = (mass w : Int) := by
  have tok : (Replay.tokens w).toList = visible (raw w) := by
    simp only [Replay.tokens, List.toList_toArray, visible, raw]
  have small : ∀ t ∈ raw w, t.label ≤ 66 := by
    intro t ht
    apply ((score_iff w).mp legal).1
    rw [← raw_labels]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have count := count_read (raw w)
  rw [raw_labels] at count
  refine ⟨?_,?_,?_⟩
  · rw [totalCharge, tok, charge_read _ small, raw_labels]
    rfl
  · rw [← Array.countP_toList, tok]
    exact count
  · rw [wordMass, ← Array.countP_toList, ← Array.foldl_toList, tok, count, mass_read,
        raw_labels, Int.one_mul, mass_eq legal]
    rfl

private theorem origin {w : Nat} (hn : 1 ≤ label w 0) (ho : location w 0 = 4) :
    (Replay.tokens w)[0]!.pos = Pos.origin := by
  have hn' : (Replay.token w 0).label ≠ 0 := Nat.ne_of_gt hn
  have eq : (Replay.token w 0).pos = Pos.origin := by
    simp only [Replay.token,ho]
    rfl
  rw [Replay.tokens, show List.range 8 = 0 :: [1,2,3,4,5,6,7] by rfl, List.map_cons,
      List.filter_cons_of_pos (by simpa using hn')]
  rw [getElem!_pos _ _ (by simp)]
  exact eq

private theorem okay {w i : Nat} (cap : upper w i ≤ 180) (hn : label w i ≠ 0)
    (hl : label w i ≤ 66) : Replay.validToken (Replay.token w i) := by
  simp only [upper, Bool.cond_eq_ite, Nat.beq_eq, if_neg hn, Nat.add_eq, rank, Nat.mul_eq,
    Nat.sub_eq] at cap
  simp only [Replay.validToken, Replay.token]
  omega

private theorem ordered {w i j : Nat} (ord : upper w i ≤ lower w j)
    (hi : label w i ≠ 0) (hj : label w j ≠ 0) (li : label w i ≤ 66)
    (lj : label w j ≤ 66) : Replay.ordered (Replay.token w i) (Replay.token w j) := by
  simp only [lower, upper, Bool.cond_eq_ite, Nat.beq_eq, if_neg hi, if_neg hj,
    Nat.add_eq, rank, Nat.mul_eq, Nat.sub_eq] at ord
  have loc : location w i ≤ location w j := by omega
  rcases Nat.eq_or_lt_of_le loc with eq|lt
  · right
    simp only [Replay.token,eq]
    exact ⟨trivial, by omega, by omega⟩
  · left
    simp only [Replay.token, Pos.before, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    omega

private theorem in_range {w i : Nat} (h : score w ≤ 5) (hi : i < 8) : label w i ≤ 66 := by
  apply ((score_iff w).mp h).1
  have eq : labels w = (List.range 8).map (label w) := rfl
  rw [eq]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem shape_canonical {w : Nat} (h : shape w = true) (legal : score w ≤ 5)
    (charge : particles w = 9) : Replay.Canonical Local.sparseTables.weights (Replay.decode w) := by
  obtain ⟨a,b,c,d,lim,ord⟩ := shape_spec h
  obtain ⟨sum,count,mass⟩ := packed_read legal
  have mag_eq : (amplitude w).natAbs = mag w := by unfold amplitude; split <;> simp
  simp only [Replay.Canonical,Replay.decode,mag_eq]
  refine ⟨sum.trans (excess_one legal charge), origin c d, a, b, ?_, ?_,
    count.symm ▸ ((score_iff w).mp legal).2, mass.symm⟩
  · intro t ht
    simp only [Replay.tokens, List.toList_toArray, List.mem_filter, List.mem_map,
      List.mem_range, bne_iff_ne] at ht
    obtain ⟨⟨i,hi,rfl⟩,hn⟩ := ht
    exact okay (lim i hi) hn (in_range legal hi)
  · rw [Replay.tokens, List.toList_toArray, List.pairwise_filter, List.pairwise_map,
        List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.getElem_range,bne_iff_ne]
    simp only [List.length_range] at hi hj
    intro a b
    exact ordered (ord i j lt hj) a b (in_range legal hi) (in_range legal hj)

theorem Verified.canonical {t : Tree} {n d : Nat} (v : Verified t n d)
    (legal : t.legal = true) (shape : t.shaped = true) :
    ∀ u ∈ Replay.decoded t, Replay.Canonical Local.sparseTables.weights u := by
  intro u hu
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
  exact shape_canonical ((treeShape t).mp shape w hw) ((treeLegal t).mp legal w hw)
    (v.readback.2.1 w hw)

end Kagome.Certificate.Packed
