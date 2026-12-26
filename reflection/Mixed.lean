import MixedRows
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option Elab.async false
namespace Kagome.Certificate.Fast.Linear.Mixed

/-- Split only the incoming records. Each outgoing record is evaluated
against every part, so no condition on cross-anchor terms is needed. -/
private theorem partitionRow (f : Nat → Bool) (x : Nat) (ys : List Nat) :
    rowEval atom x ys = rowEval atom x (ys.filter f) + rowEval atom x (ys.filter (fun y => !(f y))) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases h : f y with
    | false =>
      simp only [rowEval, List.filter_cons,h,Bool.not_false, Bool.false_eq_true,
        ↓reduceIte,Nat.add_eq,ih]
      exact Nat.add_left_comm _ _ _
    | true =>
      simp only [rowEval, List.filter_cons,h,Bool.not_true,Bool.false_eq_true,
        ↓reduceIte,Nat.add_eq,ih]
      exact (Nat.add_assoc _ _ _).symm

private theorem partitionBlock (f : Nat → Bool) (xs ys : List Nat) :
    blockEval atom ys xs =
      blockEval atom (ys.filter f) xs + blockEval atom (ys.filter (fun y => !(f y))) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [blockEval,Nat.add_eq,ih,partitionRow f x ys]
    exact Nat.add_add_add_comm _ _ _ _

private theorem empty (xs : List Nat) : blockEval atom [] xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [blockEval,rowEval,ih]

def here (a y : Nat) := Nat.beq (anchor y) (anchor a)

def parts (tab : Nat → Nat) (xs : List Nat) : Nat → List Nat → Nat
  | 0, ys => blockEval fatom ys xs
  | _+1, [] => 0
  | n+1, a::ys =>
    let yes := (a::ys).filter (here a)
    let no := (a::ys).filter (fun y => !(here a y))
    Nat.add (collapseAt yes (vecSum tab yes) a xs) (parts tab xs n no)

variable {tab : Nat → Nat}

theorem parts_eq (ok : Valid tab) (xs : List Nat) (n : Nat) (ys : List Nat)
    (hx : ∀ x ∈ xs, side x < 7) (hs : ∀ y ∈ ys, side y < 7) (hn : ys.length ≤ 255) :
    parts tab xs n ys = blockEval atom ys xs := by
  induction n generalizing ys with
  | zero =>
    rw [parts,show fatom = atom from funext (fun x => funext (fatom_eq x))]
  | succ n ih =>
    cases ys with
    | nil => exact (empty _).symm
    | cons a ys =>
      have sideOk (f : Nat → Bool) (y : Nat) (hy : y ∈ (a::ys).filter f) :=
        hs y (List.mem_filter.mp hy).1
      have bound (f : Nat → Bool) : ((a::ys).filter f).length ≤ 255 :=
        Nat.le_trans (List.length_filter_le _ _) hn
      have sameAnchor : ∀ y ∈ (a::ys).filter (here a), anchor y = anchor a :=
        fun y hy => Nat.eq_of_beq_eq_true (List.mem_filter.mp hy).2
      rw [parts,partitionBlock (here a) xs (a::ys)]
      rw [Nat.add_eq,collapseAt_eq ok a xs _ hx (sideOk _) (bound _) sameAnchor,
        ih _ (sideOk _) (bound _)]

def single (x : Nat) :=
  bif Nat.beq (ring x) 1 then 0 else fatom x x

theorem single_eq (x : Nat) : single x = blockEval atom [x] [x] := by
  simp only [single, Bool.cond_eq_ite,Nat.beq_eq,blockEval,rowEval,Nat.add_eq,
             Nat.add_zero,fatom_eq]
  split
  · rename_i h
    have z : ∀ c : Fin 13, mat c 1 1 = 128 := by decide +kernel
    have hz : value x x = 0 := by
      unfold value
      split
      · rename_i hc
        rw [h,z ⟨_,hc⟩]
        simp
      · rfl
    rw [atom_eq,hz]
    exact (Nat.zero_shiftLeft _).symm
  · rfl

def block (tab : Nat → Nat) : List Nat → Nat
  | [] => 0
  | [x] => single x
  | x::y::ys =>
    let xs := x::y::ys
    if Nat.ble xs.length 255 && xs.all (fun z => Nat.ble (side z) 6)
    then if xs.all (here x)
      then collapse (vecSum tab xs) xs
      else parts tab xs 8 xs
    else blockEval fatom xs xs

theorem block_eq (ok : Valid tab) (xs : List Nat) : block tab xs = blockEval atom xs xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => exact single_eq x
    | cons y ys =>
      rw [block]
      split
      · rename_i h
        simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at h
        have hside : ∀ z ∈ x::y::ys, side z < 7 := fun z hz => Nat.lt_succ_of_le (h.2 z hz)
        split
        · rename_i he
          simp only [List.all_eq_true,here,Nat.beq_eq] at he
          exact collapse_eq ok _ _ hside h.1
            (fun a ha => ⟨hside a ha,fun b hb => (he a ha).trans (he b hb).symm⟩)
        · exact parts_eq ok _ 8 _ hside hside h.1
      · rw [show fatom = atom from funext (fun x => funext (fatom_eq x))]

def total (tab : Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | xs::gs => Nat.add (block tab xs) (total tab gs)

theorem total_eq (ok : Valid tab) (gs : List (List Nat)) :
    total tab gs = groupEval atom gs := by
  induction gs with
  | nil => rfl
  | cons xs gs ih => rw [total,groupEval,block_eq ok,ih]

noncomputable def check (a b u v : Nat) (inside : List Nat) (lo hi p count lengths : Nat) : Bool :=
  let gs := cutGroups (unpack 8 count lengths) (clip a b u v inside)
  groupsOK lo hi gs && Nat.beq (total table gs) p

theorem checkedSegment (a b u v : Nat) (inside : List Nat) (lo hi p count lengths : Nat)
    (h : check a b u v inside lo hi p count lengths = true) :
    Segment a b u v inside lo hi p := by
  have eq : total table = groupEval atom := funext (total_eq tableValid)
  unfold check at h
  rw [eq] at h
  exact segment _ _ _ _ _ _ _ _ count lengths h

#print axioms checkedSegment
end Kagome.Certificate.Fast.Linear.Mixed
