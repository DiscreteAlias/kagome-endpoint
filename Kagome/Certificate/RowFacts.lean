import Kagome.Certificate.Replay
import Kagome.Certificate.LocalBuild
/-! Properties of the input independent of the choice of evaluator. -/
set_option autoImplicit false
namespace Kagome.Certificate.Replay
open Packed
structure RowFacts (t : Tree) (tables : Tables) : Prop where
  matrices : makeTables = .ok tables
  valid : ∀ u ∈ decoded t, Canonical tables.weights u
  unique : (decoded t).Pairwise (fun u v => u.tokens ≠ v.tokens)

theorem Properties.facts {t : Tree} {ds : List (Pos × Columns)} {tables : Tables} {r : Result}
    (h : Properties t ds tables r) : RowFacts t tables := ⟨h.matrices,h.valid,h.unique⟩

variable {t : Tree} {tables : Tables}

/-- A probe succeeds precisely on a translated bra of the indicated amplitude. -/
theorem RowFacts.find (h : RowFacts t tables) (v : Word) (c : Int) :
    (build (decoded t))[(reanchor v).2]? = some c ↔
      ∃ w ∈ t.rows, amplitude w = c ∧ ∃ z, translate z (tokens w) = v := by
  rw [build,lookup_rows_iff v c (decoded t) h.unique
    (fun u hu => ⟨(h.valid u hu).1,(h.valid u hu).2.1⟩)]
  simp only [decoded,List.mem_map]
  constructor
  · rintro ⟨u,⟨w,hw,rfl⟩,c',a⟩
    exact ⟨w,hw,c',a⟩
  · rintro ⟨w,hw,c',a⟩
    exact ⟨_,⟨w,hw,rfl⟩,c',a⟩

end Kagome.Certificate.Replay

