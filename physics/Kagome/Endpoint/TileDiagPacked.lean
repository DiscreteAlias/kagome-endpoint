import Kagome.Endpoint.TileLabelsNorm

/-! Diagonal physical contractions on all translated ring configurations. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Tile
open Finset Certificate
variable {u v : Row} {a b : Pos} {C : Finset Pos} {w v' : List Token}


private theorem decoded_labels (w : ℕ) (a : Pos) :
    (word (Replay.decode w) a).map Token.label =
      (Packed.labels w).filter (fun j => j != 0) := by
  simp only [word,translate,Array.toList_map,Replay.decode,Replay.tokens,
    List.map_map,Function.comp_def,Token.move]
  have e : Packed.labels w = ((List.range 8).map (Replay.token w)).map Token.label := rfl
  rw [e]
  conv_rhs => rw [List.filter_map]
  rfl

theorem decoded_bridges {w : ℕ}
    (hu : Replay.Canonical Local.sparseTables.weights (Replay.decode w)) (a : Pos) :
    (bridges (word (Replay.decode w) a)).card = (Packed.bridges w).length := by
  have h := good_word (a:=a) hu
  rw [bridge_card h]
  have equal : (word (Replay.decode w) a).filter (fun t => decide (64 ≤ t.label)) =
      (word (Replay.decode w) a).filter (Packed.isBridge ∘ Token.label) := by
    apply List.filter_congr
    intro t ht
    simp [Packed.isBridge,(h.1 t ht).2]
  rw [equal,← List.length_map Token.label,← List.filter_map,decoded_labels,Packed.bridges]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro j _
  by_cases hj : j = 0
  · simp [hj,Packed.isBridge]
  · simp [hj]

theorem decoded_pairs {w : ℕ}
    (hu : Replay.Canonical Local.sparseTables.weights (Replay.decode w))
    (c : ∀ t ∈ word (Replay.decode w) a, t.pos ∈ C) :
    (∑ z ∈ C, (Packed.pairCount (label (word (Replay.decode w) a) z) : ℤ)) = Packed.pairs w := by
  let f := fun j => if j < 64 then (Packed.pairCount j : ℤ) else 0
  have eq : (∑ z ∈ C, (Packed.pairCount (label (word (Replay.decode w) a) z) : ℤ)) =
      (((word (Replay.decode w) a).map Token.label).map f).sum := by
    rw [label_sum (good_word hu) c (fun j => (Packed.pairCount j : ℤ)) (by decide +kernel)]
    simp only [List.map_map,Function.comp_def,f,Token.isRing,decide_eq_true_eq]
  rw [eq,decoded_labels,Packed.pairs,Packed.changed]
  generalize Packed.labels w = xs
  induction xs with
  | nil => simp
  | cons j xs ih =>
    by_cases hz : j = 0
    · simp [hz,Packed.isChanged,ih] at *
    by_cases hs : j < 64
    · have pos : 0 < j := by omega
      rw [List.filter_cons,List.filter_cons,if_pos (show (j != 0) = true by simp [hz]),
          if_pos (show Packed.isChanged j = true by simp [Packed.isChanged,hs,pos])]
      simp [f,hs] at *
      assumption
    · rw [List.filter_cons,List.filter_cons,if_pos (show (j != 0) = true by simp [hz]),
          if_neg (show ¬Packed.isChanged j = true by simp [Packed.isChanged,hs])]
      simp [f,hs] at *
      assumption

end Kagome.Endpoint.Tile
