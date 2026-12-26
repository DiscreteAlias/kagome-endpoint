import Kagome.Certificate.Moment
import Kagome.Certificate.Readback
import Kagome.Certificate.Overlap

/-!
One-excess replay on the embedded data itself. There is no file access,
parsing or table input to the contraction. The table is an output. The
theorems in this module establish what the executable test implies.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Replay
open Packed

def token (w i : Nat) : Token :=
  let t := location w i
  ⟨⟨(t/9 : Nat), (t%9 : Nat) - (4 : Int)⟩,label w i⟩

def tokens (w : Nat) : Word :=
  (((List.range 8).map (token w)).filter (fun t => t.label != 0)).toArray

def decode (w : Nat) : Row := ⟨amplitude w,tokens w,mass w⟩
def decoded (t : Tree) := t.rows.map decode

def validToken (t : Token) : Prop :=
  0 ≤ t.pos.x ∧ t.pos.x ≤ 4 ∧ t.pos.y.natAbs ≤ 4 ∧ 1 ≤ t.label ∧ t.label ≤ 66
instance (t : Token) : Decidable (validToken t) := by unfold validToken; infer_instance

def ordered (t u : Token) : Prop :=
  t.pos.before u.pos = true ∨
  (t.pos = u.pos ∧ t.label < u.label ∧ 64 ≤ u.label)
instance (t u : Token) : Decidable (ordered t u) := by unfold ordered; infer_instance

def Canonical (weights : Array Int) (r : Row) : Prop :=
  totalCharge r.tokens = 1 ∧ r.tokens[0]!.pos = .origin ∧
  0 < r.coeff.natAbs ∧ r.coeff.natAbs ≤ 1000000 ∧
  (∀ t ∈ r.tokens.toList, validToken t) ∧ r.tokens.toList.Pairwise ordered ∧
  r.tokens.countP Token.isRing ≤ 5 ∧ r.mass = wordMass weights r.tokens

instance (weights : Array Int) (r : Row) : Decidable (Canonical weights r) := by
  unfold Canonical
  infer_instance

def build (rows : List Row) := rows.foldl indexStep (∅ : Index)

def witness (rows : List Row) : Witness := ⟨rows.toArray, build rows, {}⟩

/-- Validate canonical representatives, exact mass, sector and distinctness,
then run the complete local operator contraction on all rows. -/
def run (t : Tree) : Option Result := do
  let .ok tables := makeTables | none
  let rows := decoded t
  if !(rows.all (fun r => decide (Canonical tables.weights r))) then none else
    let w := witness rows
    if w.index.size != rows.length then none else
      match contract tables w with
      | .ok r => some r
      | .error _ => none

def output (t : Tree) : Option (List (Pos × Columns)) :=
  (run t).map fun r => r.shifts.toList

theorem decode_norm (w : Nat) : (decode w).norm = (dTerm w : Int) := by
  rw [normTerm_eq]
  simp only [Row.norm,decode,Int.mul_comm,Int.mul_assoc]

private theorem size_bound (rs : List Row) (m : Index) :
    (rs.foldl indexStep m).size ≤ m.size + rs.length := by
  induction rs generalizing m with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons,List.length_cons]
    have h := ih (indexStep m r)
    have b : (indexStep m r).size ≤ m.size + 1 := by
      rw [indexStep, Std.HashMap.containsThenInsert_snd, Std.HashMap.size_insert]
      split <;> omega
    omega

private theorem distinct {rs : List Row} {m : Index}
    (eq : (rs.foldl indexStep m).size = m.size + rs.length) :
    rs.Pairwise (fun r s => r.tokens ≠ s.tokens) ∧ ∀ r ∈ rs, r.tokens ∉ m := by
  induction rs generalizing m with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons,List.length_cons] at eq
    have h := size_bound rs (indexStep m r)
    have sz : (indexStep m r).size = if r.tokens ∈ m then m.size else m.size + 1 := by
      rw [indexStep,Std.HashMap.containsThenInsert_snd,Std.HashMap.size_insert]
    have fresh : r.tokens ∉ m := by
      intro bad
      rw [if_pos bad] at sz
      omega
    rw [if_neg fresh] at sz
    obtain ⟨tail,more⟩ := ih (m := indexStep m r) (by omega)
    simp only [indexStep, Std.HashMap.containsThenInsert_snd, Std.HashMap.mem_insert,
      not_or] at more
    rw [List.pairwise_cons,List.forall_mem_cons]
    exact ⟨⟨fun s hs => fun e => (more s hs).1 (by simp [e]),tail⟩,
      fresh, fun s hs => (more s hs).2⟩

structure Properties (t : Tree) (ds : List (Pos × Columns)) (tables : Tables) (r : Result) : Prop where
  matrices : makeTables = .ok tables
  valid : ∀ u ∈ decoded t, Canonical tables.weights u
  unique : (decoded t).Pairwise (fun u v => u.tokens ≠ v.tokens)
  evaluation : contract tables (witness (decoded t)) = .ok r
  exactTable : r.shifts.toList = ds

theorem complete {t : Tree} {ds : List (Pos × Columns)} (eq : output t = some ds) :
    ∃ tables r, Properties t ds tables r := by
  unfold output run at eq
  cases hm : makeTables with
  | error _ => simp [hm] at eq
  | ok a =>
    have ok : (decoded t).all (fun u => decide (Canonical a.weights u)) = true := by
      apply Classical.byContradiction
      intro h
      simp only [hm,Bool.not_eq_true',Bool.eq_false_iff.mpr h,↓reduceIte,Option.map_none,reduceCtorEq] at eq
    have good : ∀ u ∈ decoded t, Canonical a.weights u := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using ok
    have sz : (witness (decoded t)).index.size = (decoded t).length := by
      apply Classical.byContradiction
      intro h
      simp [hm,h] at eq
    have uniq := (distinct (rs:=decoded t) (m:=∅) (by
      rw [Std.HashMap.size_empty,Nat.zero_add]
      exact sz)).1
    cases h : contract a (witness (decoded t)) with
    | error _ => simp [hm,sz,h] at eq
    | ok r =>
      refine ⟨a,r,hm,good,uniq,h,?_⟩
      simp only [hm,ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,sz, bne_self_eq_false,h] at eq
      exact Option.some.inj eq

variable {t : Tree} {ds : List (Pos × Columns)} {tables : Tables} {r : Result}

/-- A probe succeeds precisely on a translated bra of the indicated amplitude. -/
theorem Properties.find (h : Properties t ds tables r) (v : Word) (c : Int) :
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

