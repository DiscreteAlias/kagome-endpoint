import Kagome.Certificate.FastEvents

/-! Exact coding of ordered exteriors and their active factors. The high
bits encode every spectator. No fingerprint or probabilistic equality is used. -/
set_option autoImplicit false
namespace Kagome.Certificate.Fast
open Exterior
set_option maxHeartbeats 2000000

def posOK (z : Pos) : Prop := -1 ≤ z.x ∧ z.x ≤ 5 ∧ -4 ≤ z.y ∧ z.y ≤ 5

def smallTok (u : Token) : Prop :=
  -5 ≤ u.pos.x ∧ u.pos.x ≤ 5 ∧ -9 ≤ u.pos.y ∧ u.pos.y ≤ 9 ∧ 1 ≤ u.label ∧ u.label ≤ 66

def tokenCode (u : Token) : Nat :=
  ((u.pos.x + 8).toNat * 32 + (u.pos.y + 12).toNat) * 128 + u.label

def outsideCode : List Token → Nat
  | [] => 0
  | t :: ts => Nat.add (tokenCode t) (Nat.shiftLeft (outsideCode ts) 16)

theorem outside_eq {xs ys : List Token} (hx : ∀ x ∈ xs, smallTok x) (hy : ∀ y ∈ ys, smallTok y) :
    outsideCode xs = outsideCode ys ↔ xs = ys := by
  refine ⟨?_,congrArg _⟩
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys =>
      have h := hy y (by simp)
      simp only [outsideCode, Nat.add_eq, tokenCode] 
      unfold smallTok at h
      omega
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    obtain ⟨a,b⟩ := hx
    unfold smallTok at a
    cases ys with
    | nil =>
      simp only [outsideCode, Nat.add_eq,tokenCode]
      omega
    | cons y ys =>
      rw [List.forall_mem_cons] at hy
      obtain ⟨c,d⟩ := hy
      unfold smallTok at c
      intro h
      change tokenCode x + (outsideCode xs <<< 16) = tokenCode y + (outsideCode ys <<< 16) at h
      simp only [tokenCode,Nat.shiftLeft_eq,show 2^16 = 65536 by rfl] at h
      have h₁ : x = y := by
        cases x; cases y
        simp only [Token.mk.injEq,show ∀ p q : Pos, p = q ↔ p.x = q.x ∧ p.y = q.y by
          intro p q; cases p; cases q; simp]
        simp only at a c h
        omega
      subst y
      rw [ih b d (by omega)]

def Fits (e : Hit) : Prop :=
  e.side < 7 ∧ posOK e.focus.anchor ∧ e.focus.coeff.natAbs ≤ 1000000 ∧
  0 < factor e.focus.outside ∧ factor e.focus.outside < 67108864 ∧
  ∀ u ∈ e.focus.outside, smallTok u

private theorem fold_bound (ls : List Nat) (a : Int) (ha : 0 < a) :
    let b := ls.foldl (fun v j => v * ringNorm j) a
    0 < b ∧ b ≤ a * 12^ls.length := by
  induction ls generalizing a with
  | nil => simp [ha]
  | cons j js ih =>
    have b : 0 < ringNorm j ∧ ringNorm j ≤ 12 := by unfold ringNorm; split <;> first | omega | (split <;> first | omega | (split <;> omega))
    have c := ih (a * ringNorm j) (Int.mul_pos ha b.1)
    refine ⟨c.1,Int.le_trans c.2 ?_⟩
    rw [List.length_cons,Int.pow_succ,Int.mul_comm _ 12,← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left b.2 (by omega))
      (Int.pow_nonneg (by decide))

private theorem factor_bound {ts : List Token} (h : ts.countP Token.isRing ≤ 5) :
    0 < factor ts ∧ factor ts < 67108864 := by
  let ls := ts.filterMap (fun t => if t.isRing then some t.label else none)
  have eq : ls.length = ts.countP Token.isRing := by
    unfold ls
    clear h
    induction ts with
    | nil => rfl
    | cons t ts ih => cases e : t.isRing <;> simp [e,ih]
  have hc : ls.length ≤ 5 := by omega
  have b := fold_bound ls 1 (by decide)
  rw [Int.one_mul] at b
  have m : ∀ n : Fin 6, (0:Int) < 6^(5-n.val) ∧ (6:Int)^(5-n.val) * 12^n.val < 67108864 := by
    decide +kernel
  have bm := m ⟨ls.length, by omega⟩
  exact ⟨Int.mul_pos bm.1 b.1,Int.lt_of_le_of_lt
    (Int.mul_le_mul_of_nonneg_left b.2 (Int.le_of_lt bm.1)) bm.2⟩

private theorem fits' {r : Row} (can : Replay.Canonical Local.sparseTables.weights r)
    {c : Nat} (hc : c < 7) {z : Pos} (hz : posOK z)
    {o : Option Token} (ho : Local.bridgeOnly o) : Fits ⟨c, exterior r z o⟩ := by
  have h := factor_bound (Local.exterior_count (t:=Local.sparseTables) can z o ho)
  refine ⟨hc,hz,can.2.2.2.1,h.1,h.2,?_⟩
  intro u hu
  simp only [exterior,List.mem_filterMap] at hu
  obtain ⟨v,hv,he⟩ := hu
  have hv' := can.2.2.2.2.1 v hv
  split at he
  · contradiction
  · cases he
    simp only [smallTok, Pos.minus]
    unfold Replay.validToken at hv'
    unfold posOK at hz
    omega

theorem fits {rs : List Row} (valid : ∀ r ∈ rs, Replay.Canonical Local.sparseTables.weights r)
    {e : Hit} (he : e ∈ stream rs) : Fits e := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp he
  obtain ⟨t,ht,m⟩ := List.mem_flatMap.mp h
  have can := valid r hr
  have p := can.2.2.2.2.1 t ht
  unfold Replay.validToken at p
  have b : posOK t.pos := by unfold posOK; omega
  unfold emit at m
  split at m
  · rw [List.mem_singleton] at m
    subst e
    exact fits' can (by decide) b (by simp [Local.bridgeOnly])
  next hn =>
    have hn' : t.isRing = false := Bool.eq_false_iff.mpr hn
    have l : 64 ≤ t.label := by simpa [Token.isRing] using hn
    have br : Local.bridgeOnly (some t) := by simp [Local.bridgeOnly,hn']
    rw [if_pos (by omega)] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact fits' can (by omega) b br
    · apply fits' can (by omega) _ br
      have a : t.label - 64 = 0 ∨ t.label - 64 = 1 ∨ t.label - 64 = 2 := by omega
      rcases a with a|a|a <;> simp [posOK,Pos.plus,a,step] <;> omega

def anchorCode (z : Pos) : Nat := (z.x + 2).toNat * 32 + (z.y + 8).toNat

def encode (e : Hit) : Nat :=
  e.side + 8 * (e.focus.ring.val + 64 * (anchorCode e.focus.anchor + 256 *
    ((e.focus.coeff + 1048576).toNat + 2097152 * ((factor e.focus.outside).toNat +
       67108864 * outsideCode e.focus.outside))))

def codes (w : Nat) := (hits (Replay.decode w)).map encode

theorem stream_codes (t : Packed.Tree) :
    t.rows.flatMap codes = (stream (Replay.decoded t)).map encode := by
  simp only [stream,Replay.decoded,List.flatMap_map,List.map_flatMap]
  rfl

end Kagome.Certificate.Fast
