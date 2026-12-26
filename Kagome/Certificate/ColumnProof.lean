import Kagome.Certificate.RowFacts
import Kagome.Certificate.Sheet
import Kagome.Certificate.ExteriorProof
import Kagome.Certificate.LocalBuild

/-!
All five columns as a mathematical function of the packed records.
The universal proofs here use no compiler evaluation. The computational certificates
are isolated in the evaluations directory.
-/
set_option autoImplicit false
namespace Kagome.Certificate
open Packed Packet

namespace Exterior

def direct (t : Tree) (z : Pos) : Columns where
  ringKinetic := kinetic (Replay.decoded t) z
  bridgeDiagonal := if z = Pos.origin then ((t.rows.map bridgeTerm).sum : Int) else 0
  radialHopping := hopping (Replay.decoded t) z
  ringDensity := if z = Pos.origin then ((t.rows.map ringTerm).sum : Int) else 0
  radialDensity := density (Replay.decoded t) z

def entryAt (ds : Table) (z : Pos) : Columns :=
  ((ds.find? fun e => e.1 == z).map Prod.snd).getD {}

def support (ds : Table) : List Pos := ds.map Prod.fst

def ExactSupport (ds : Table) : Prop :=
  (support ds).Nodup ∧ (∀ e ∈ ds, entryAt ds e.1 = e.2) ∧
  expected ds Columns.bridgeDiagonal Pos.origin = total Columns.bridgeDiagonal ds ∧
  expected ds Columns.ringDensity Pos.origin = total Columns.ringDensity ds

theorem triangle_support : ExactSupport Shifts.triangle := by
  unfold ExactSupport
  decide +kernel

theorem mobile_support : ExactSupport Shifts.mobile := by
  unfold ExactSupport
  decide +kernel

private theorem zero_off {ds : Table} {f : Columns → Int}
    (h : ∀ e ∈ ds, e.1 ≠ Pos.origin → f e.2 = 0)
    (z : Pos) (hz : z ≠ Pos.origin) : expected ds f z = 0 := by
  unfold expected
  split
  · rfl
  next e he =>
    have hz' : e.1 = z := eq_of_beq (show (e.1 == z) = true from
      List.find?_some (p := fun a : Pos × Columns => a.1 == z) he)
    exact h e (List.mem_of_find?_eq_some he) (fun g => hz (hz'.symm.trans g))

private theorem reconstruct (ds : Table) (z : Pos) :
    Columns.mk (expected ds Columns.ringKinetic z) (expected ds Columns.bridgeDiagonal z)
      (expected ds Columns.radialHopping z) (expected ds Columns.ringDensity z)
      (expected ds Columns.radialDensity z) = entryAt ds z := by
  unfold expected entryAt
  cases ds.find? (fun e => e.1 == z) <;> rfl

theorem all_columns {s : Sheet} (diagonal : s.diagonalAgreement)
    (hs : ExactSupport s.entries) (pairs : Formula s.tree s.entries) (z : Pos) :
    direct s.tree z = entryAt s.entries z := by
  obtain ⟨a,b,c⟩ := pairs z
  rw [← reconstruct,direct,a,b,c]
  by_cases hz : z = Pos.origin
  · subst z
    rw [if_pos rfl,if_pos rfl,diagonal.1,diagonal.2.1,hs.2.2.1,hs.2.2.2]
  · rw [if_neg hz,if_neg hz,
      zero_off (f:=Columns.bridgeDiagonal) (fun e he n => (diagonal.2.2 e he n).1) z hz,
      zero_off (f:=Columns.ringDensity) (fun e he n => (diagonal.2.2 e he n).2) z hz]

end Exterior

open Exterior

def evaluated (t : Tree) (zs : List Pos) : Table :=
  zs.map fun z => (z,direct t z)

/-- The physical conclusions use the row invariants and exact values at every
displacement. An executable transcript can supply the invariants separately. -/
structure ExactColumns (s : Sheet) : Prop where
  table : Replay.RowFacts s.tree Local.sparseTables
  positions : (support s.entries).Nodup
  values : ∀ z, direct s.tree z = entryAt s.entries z
  actual : ∀ e ∈ s.entries, direct s.tree e.1 = e.2

theorem close_of_formula {s : Sheet} (hd : s.diagonalAgreement) (hs : ExactSupport s.entries)
    (rows : Replay.RowFacts s.tree Local.sparseTables)
    (pairs : Formula s.tree s.entries) : ExactColumns s := by
  have exacts := all_columns hd hs pairs
  exact ⟨rows,hs.1,exacts,fun e he => (exacts e.1).trans (hs.2.1 e he)⟩

theorem ExactColumns.outside {s : Sheet} (h : ExactColumns s) (z : Pos) (hz : z ∉ support s.entries) :
    direct s.tree z = {} := by
  rw [h.values,entryAt]
  cases e : s.entries.find? (fun u => u.1 == z) with
  | none => rfl
  | some u =>
    have he : u.1 = z := eq_of_beq (show (u.1 == z) = true from
      List.find?_some (p:= fun x : Pos × Columns => x.1 == z) e)
    exact False.elim (hz (List.mem_map.mpr ⟨u,List.mem_of_find?_eq_some e,he⟩))

theorem ExactColumns.recover {s : Sheet} (h : ExactColumns s) :
    evaluated s.tree (support s.entries) = s.entries := by
  unfold evaluated support
  rw [List.map_map]
  refine Eq.trans ?_ (List.map_id s.entries)
  apply List.map_congr_left
  intro e he
  exact Prod.ext rfl (h.actual e he)

theorem ExactColumns.lookup {s : Sheet} (h : ExactColumns s) (v : Word) (c : Int) :
    (Replay.build (Replay.decoded s.tree))[(reanchor v).2]? = some c ↔
      ∃ w ∈ s.tree.rows, amplitude w = c ∧ ∃ z, translate z (Replay.tokens w) = v := by
  have r := h.table
  exact r.find v c

/-- Two separate routes start from the same packed tree. The first uses
the ordered executable transitions, the second an unrestricted pair sum. -/
structure Closed (s : Sheet) : Prop where
  table : ∃ r, Replay.Properties s.tree s.entries Local.sparseTables r
  positions : (support s.entries).Nodup
  values : ∀ z, direct s.tree z = entryAt s.entries z
  actual : ∀ e ∈ s.entries, direct s.tree e.1 = e.2

theorem close {s : Sheet} (hd : s.diagonalAgreement) (hs : ExactSupport s.entries)
    (viaRows : Replay.output s.tree = some s.entries)
    (viaPairs : check s.tree s.entries = true) : Closed s := by
  obtain ⟨t,r,h⟩ := Replay.complete viaRows
  have ht : t = Local.sparseTables := Except.ok.inj (h.matrices.symm.trans Local.makeTables_eq)
  subst t
  have exacts := all_columns hd hs (sound viaPairs)
  exact ⟨⟨r,h⟩,hs.1,exacts,fun e he => (exacts e.1).trans (hs.2.1 e he)⟩

theorem Closed.outside {s : Sheet} (h : Closed s) (z : Pos) (hz : z ∉ support s.entries) :
    direct s.tree z = {} := by
  rw [h.values,entryAt]
  cases e : s.entries.find? (fun u => u.1 == z) with
  | none => rfl
  | some u =>
    have he : u.1 = z := eq_of_beq (show (u.1 == z) = true from
      List.find?_some (p:= fun x : Pos × Columns => x.1 == z) e)
    exact False.elim (hz (List.mem_map.mpr ⟨u,List.mem_of_find?_eq_some e,he⟩))

theorem Closed.exactColumns {s : Sheet} (h : Closed s) : ExactColumns s := by
  obtain ⟨_,p⟩ := h.table
  exact ⟨p.facts,h.positions,h.values,h.actual⟩

theorem Closed.recover {s : Sheet} (h : Closed s) :
    evaluated s.tree (support s.entries) = s.entries := by
  unfold evaluated support
  rw [List.map_map]
  refine Eq.trans ?_ (List.map_id s.entries)
  apply List.map_congr_left
  intro e he
  exact Prod.ext rfl (h.actual e he)

theorem Closed.lookup {s : Sheet} (h : Closed s) (v : Word) (c : Int) :
    (Replay.build (Replay.decoded s.tree))[(reanchor v).2]? = some c ↔
      ∃ w ∈ s.tree.rows, amplitude w = c ∧ ∃ z, translate z (Replay.tokens w) = v := by
  obtain ⟨_,r⟩ := h.table
  exact r.find v c

end Kagome.Certificate

