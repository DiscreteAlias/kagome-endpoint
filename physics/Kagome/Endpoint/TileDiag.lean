import Kagome.Endpoint.TileDiagPacked
import Kagome.Endpoint.TileDiagLocal

/-! Exact summation of the norm, ring density and bridge diagonal
over all pairs of translated words. The Gram factor kills all pairs
except one matching representative at equal packet positions. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Tile
open Finset Certificate
variable {u v : Row} {a b : Pos} {C : Finset Pos} {rs : List Row} {s : Sheet}

theorem word_parts (hu : Replay.Canonical Local.sparseTables.weights u)
    (hv : Replay.Canonical Local.sparseTables.weights v)
    (e : translate a u.tokens = translate b v.tokens) :
    a = b ∧ u.tokens = v.tokens := by
  have key (x : Row) (c : Pos) (h : Replay.Canonical Local.sparseTables.weights x) :
      reanchor (translate c x.tokens) = (c,x.tokens) := by
    rw [reanchor_translate (nonempty_of_charge h.1)]
    simp [reanchor,h.2.1,Pos.plus,Pos.origin]
  exact Prod.mk.inj ((key u a hu).symm.trans ((congrArg reanchor e).trans (key v b hv)))

theorem gram_parts (hu : Replay.Canonical Local.sparseTables.weights u)
    (hv : Replay.Canonical Local.sparseTables.weights v)
    (c : ∀ t ∈ word u a, t.pos ∈ C) (d : ∀ t ∈ word v b, t.pos ∈ C)
    (nz : rowGram C (word u a) (word v b) ≠ 0) :
    a = b ∧ u.tokens = v.tokens := by
  have eq : bridges (word u a) = bridges (word v b) := by
    by_contra ne
    exact nz (if_neg ne)
  rw [rowGram,if_pos eq] at nz
  apply word_parts hu hv
  apply word_inj hu hv c d _ eq
  intro z hz
  by_contra ne
  exact nz (prod_eq_zero hz (by rw [gram_eq,if_neg ne]))

private theorem token_eq (h : rs.Pairwise (fun u v => u.tokens ≠ v.tokens))
    (hu : u ∈ rs) (hv : v ∈ rs) (he : u.tokens = v.tokens) : u = v := by
  induction rs with
  | nil => simp at hu
  | cons x xs ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hu with rfl|hu1 <;> rcases List.mem_cons.mp hv with rfl|hv1
    · rfl
    · exact (hd _ hv1 he).elim
    · exact (hd _ hu1 he.symm).elim
    · exact ih ht hu1 hv1

private theorem same_pos (a b : Pos) : b.minus a = Pos.origin ↔ a = b := by
  cases a; cases b; simp [Pos.minus,Pos.origin]; omega

private theorem row_sum (hu : u ∈ rs) (valid : ∀ v ∈ rs, Replay.Canonical Local.sparseTables.weights v)
    (distinct : rs.Pairwise (fun u v => u.tokens ≠ v.tokens)) (ha : Fits C rs a) (hb : Fits C rs b)
    (F : List Token → List Token → ℤ)
    (off : ∀ v ∈ rs, rowGram C (word u a) (word v b) = 0 → F (word u a) (word v b) = 0) :
    (rs.map fun v => u.coeff * v.coeff * F (word u a) (word v b)).sum =
      if a = b then u.coeff * u.coeff * F (word u a) (word u a) else 0 := by
  classical
  have nd : rs.Nodup := List.Pairwise.imp (fun h e => h (congrArg Row.tokens e)) distinct
  have z (v) (hv : v ∈ rs) (h : a ≠ b ∨ u ≠ v) : F (word u a) (word v b) = 0 := by
    apply off v hv
    by_contra nz
    obtain ⟨ab,eq⟩ := gram_parts (valid u hu) (valid v hv) (ha u hu).1 (hb v hv).1 nz
    exact h.elim (fun bad => bad ab) (fun bad => bad (token_eq distinct hu hv eq))
  rw [← List.sum_toFinset _ nd]
  by_cases he : a = b
  · rw [if_pos he,sum_eq_single_of_mem u (List.mem_toFinset.mpr hu)]
    · rw [he]
    · intro v hv neq
      rw [z v (List.mem_toFinset.mp hv) (.inr (Ne.symm neq)),mul_zero]
  · rw [if_neg he]
    apply sum_eq_zero
    intro v hv
    rw [z v (List.mem_toFinset.mp hv) (.inl he),mul_zero]

private theorem mul_map_sum {α : Type} (n : ℤ) (xs : List α) (F : α → ℤ) :
    n * (xs.map F).sum = (xs.map fun x => n * F x).sum := by
  induction xs <;> simp_all [mul_add]

private theorem diag_sum (h : ExactColumns s)
    (ha : Fits C (Replay.decoded s.tree) a) (hb : Fits C (Replay.decoded s.tree) b)
    (F : List Token → List Token → ℤ) (D : ℕ → ℕ)
    (off : ∀ u ∈ Replay.decoded s.tree, ∀ v ∈ Replay.decoded s.tree,
      rowGram C (word u a) (word v b) = 0 → F (word u a) (word v b) = 0)
    (diag : ∀ (x : ℕ) (u : Row), u = Replay.decode x →
        Replay.Canonical Local.sparseTables.weights u →
        (∀ t ∈ word u a, t.pos ∈ C) →
        (∀ k ∈ bridges (word u a), k.1.plus (step k.2) ∈ C) →
        6^6 * (u.coeff * u.coeff * F (word u a) (word u a)) = 6^C.card * D x) :
    6^C.card * (if a = b then ((s.tree.rows.map D).sum : ℤ) else 0) =
    6^6 * rowPairs (Replay.decoded s.tree) a b F := by
  have p := h.table
  let rs := Replay.decoded s.tree
  let G := fun u : Row =>
    if a = b then u.coeff * u.coeff * F (word u a) (word u a) else 0
  have one : rowPairs rs a b F = (rs.map G).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro u hu
    exact row_sum hu p.valid p.unique ha hb F (off u hu)
  rw [one,mul_map_sum _ rs G]
  unfold rs Replay.decoded
  rw [List.map_map]
  change _ = (s.tree.rows.map (fun x => (6:ℤ)^6 * G (Replay.decode x))).sum
  by_cases e : a = b
  · rw [if_pos e,Nat.cast_list_sum,List.map_map,mul_map_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    have hu : Replay.decode x ∈ Replay.decoded s.tree := List.mem_map.mpr ⟨x,hx,rfl⟩
    have inC := ha _ hu
    unfold G
    rw [if_pos e]
    exact (diag x _ rfl (p.valid _ hu) inC.1 inC.2).symm
  · simp [G,e]


private theorem internal (h : ∀ t ∈ word u a, t.pos ∈ C)
    (g : ∀ k ∈ bridges (word u a), k.1.plus (step k.2) ∈ C) :
    RingGeometry.Internal C (bridges (word u a)) :=
  fun k hk => ⟨h _ (mem_bridges.mp hk),g k hk⟩

private theorem scaled_norm {x : ℕ}
    (hu : Replay.Canonical Local.sparseTables.weights (Replay.decode x))
    (c : ∀ t ∈ word (Replay.decode x) a, t.pos ∈ C) :
    6^6 * ((Replay.decode x).coeff * (Replay.decode x).coeff *
      rowGram C (word (Replay.decode x) a) (word (Replay.decode x) a)) =
      6^C.card * Packed.dTerm x := by
  rw [rowGram_self,mul_left_comm, norm_product hu c,← Replay.decode_norm]
  unfold Row.norm
  ring

theorem rowGram_sum (h : ExactColumns s)
    (ha : Fits C (Replay.decoded s.tree) a) (hb : Fits C (Replay.decoded s.tree) b) :
    6^C.card * (if a = b then (rowNorm s.tree : ℤ) else 0) =
      6^6 * rowPairs (Replay.decoded s.tree) a b (rowGram C) := by
  apply diag_sum h ha hb _ Packed.dTerm
  · exact fun _ _ _ _ z => z
  · rintro x _ rfl hu c _
    exact scaled_norm hu c

theorem ringP_sum (h : ExactColumns s)
    (ha : Fits C (Replay.decoded s.tree) a) (hb : Fits C (Replay.decoded s.tree) b) :
    6^C.card * (Local.blockColumns s.tree (b.minus a)).ringDensity =
      6^6 * rowPairs (Replay.decoded s.tree) a b (totalPair C ringP) := by
  simp only [Local.blockColumns,same_pos]
  apply diag_sum h ha hb _ Packed.ringTerm
  · intro u _ v _ z
    rw [ringP_total,z,zero_mul]
  · rintro x _ rfl hu c _
    rw [ringP_total,decoded_pairs hu c,← mul_assoc _ (rowGram _ _ _) _,← mul_assoc _ (_ * rowGram _ _ _) _,scaled_norm hu c,Packed.ringTerm]
    push_cast
    ring

theorem bridgeD_sum (h : ExactColumns s)
    (ha : Fits C (Replay.decoded s.tree) a) (hb : Fits C (Replay.decoded s.tree) b) :
    6^C.card * (Local.blockColumns s.tree (b.minus a)).bridgeDiagonal =
      6^6 * rowPairs (Replay.decoded s.tree) a b (totalPair C bridgeD) := by
  simp only [Local.blockColumns,same_pos]
  apply diag_sum h ha hb _ Packed.bridgeTerm
  · intro u hu v _ z
    rw [bridgeD_total (internal (ha u hu).1 (ha u hu).2),z,zero_mul]
  · rintro x _ rfl hu c g
    rw [bridgeD_total (internal c g),decoded_bridges hu a,← mul_assoc _ (rowGram _ _ _) _,← mul_assoc _ (_ * rowGram _ _ _) _,scaled_norm hu c,
      Packed.bridgeTerm]
    push_cast
    ring

end Kagome.Endpoint.Tile
