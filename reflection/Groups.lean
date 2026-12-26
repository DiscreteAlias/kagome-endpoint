import PlainDigits

/-!
Certified contraction within groups of packed records. Every record is
positive and its key is all bits above bit 63. Records within each group
share a key. Keys increase strictly across groups. The proof below replaces
the full ordered double sum with independent squares for the groups.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Fast

def extKey (x : Nat) : Nat := Nat.shiftRight x 64

/-- Bounds on the group keys are half-open. Empty input is allowed, but
each individual group must be nonempty. -/
def groupsOK (lo hi : Nat) : List (List Nat) → Bool
  | [] => true
  | [] :: _ => false
  | (x::xs) :: gs =>
    let k := extKey x
    Nat.ble lo k && Nat.blt k hi &&
      (x::xs).all (fun y => Nat.ble 1 y && extKey y == k) &&
      groupsOK (Nat.add k 1) hi gs

def rowEval (f : Nat → Nat → Nat) (x : Nat) : List Nat → Nat
  | [] => 0
  | y::ys => Nat.add (f x y) (rowEval f x ys)

def blockEval (f : Nat → Nat → Nat) (ys : List Nat) : List Nat → Nat
  | [] => 0
  | x::xs => Nat.add (rowEval f x ys) (blockEval f ys xs)

def groupEval (f : Nat → Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | xs::gs => Nat.add (blockEval f xs xs) (groupEval f gs)

def pairTotal (g : Nat → Nat → Nat → Nat) (xs ys : List Nat) (i : Nat) : Nat :=
  (xs.map fun x => (ys.map fun y => if extKey x = extKey y then g x y i else 0).sum).sum

def inBounds (lo hi : Nat) (xs : List Nat) : Prop :=
  ∀ x ∈ xs, 0 < x ∧ lo ≤ extKey x ∧ extKey x < hi

variable {lo mid hi : Nat} {xs ys : List Nat} {gs : List (List Nat)}
  {f : Nat → Nat → Nat} {g : Nat → Nat → Nat → Nat} {p q : Nat}

private theorem unpack {x : Nat}
    (ok : groupsOK lo hi ((x::xs)::gs) = true) :
    lo ≤ extKey x ∧ extKey x < hi ∧
      (∀ y ∈ x::xs, 0 < y ∧ extKey y = extKey x) ∧
      groupsOK (extKey x+1) hi gs = true := by
  simpa only [groupsOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    List.all_eq_true, beq_iff_eq, and_assoc] using ok

theorem groups_bounds (ok : groupsOK lo hi gs = true) : inBounds lo hi gs.flatten := by
  induction gs generalizing lo with
  | nil => simp [inBounds]
  | cons zs gs ih =>
    cases zs with
    | nil => simp [groupsOK] at ok
    | cons x zs =>
      obtain ⟨a,b,c,d⟩ := unpack ok
      intro y hy
      rw [List.flatten_cons,List.mem_append] at hy
      rcases hy with hy|hy
      · have ⟨pos,e⟩ := c y hy
        exact ⟨pos, e.symm ▸ a, e.symm ▸ b⟩
      · obtain ⟨pos,l,r⟩ := ih d y hy
        exact ⟨pos,by omega,r⟩

theorem inBounds.join (a : inBounds lo mid xs) (b : inBounds mid hi ys)
    (l : lo ≤ mid) (r : mid ≤ hi) : inBounds lo hi (xs ++ ys) := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨pos,m,n⟩ := a x hx
    exact ⟨pos,m,by omega⟩
  · obtain ⟨pos,m,n⟩ := b x hx
    exact ⟨pos,by omega,n⟩

theorem GoodSum.weaken {n m : Nat} {d : Nat → Nat} (h : GoodSum n p d)
    (le : n ≤ m) : GoodSum m p d := by
  intro i
  obtain ⟨a,l,r,hp,b⟩ := h i
  exact ⟨Nat.le_trans a (Nat.mul_le_mul_right _ le),l,r,hp,
    Nat.le_trans b (Nat.mul_le_mul_right _ le)⟩

private theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Nat.add_assoc]

private theorem zero_sum (zs : List Nat) (a : Nat → Nat)
    (h : ∀ z ∈ zs, a z = 0) : (zs.map a).sum = 0 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons,List.sum_cons,h.1,ih h.2,Nat.add_zero]

private theorem cross (ne : ∀ x ∈ xs, ∀ y ∈ ys, extKey x ≠ extKey y) (i : Nat) :
    pairTotal g xs ys i = 0 := by
  apply zero_sum
  intro x hx
  apply zero_sum
  exact fun y hy => if_neg (ne x hx y hy)

private theorem append_right (g : Nat → Nat → Nat → Nat) (zs xs ys : List Nat) (i : Nat) :
    pairTotal g zs (xs ++ ys) i = pairTotal g zs xs i + pairTotal g zs ys i := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [pairTotal,List.map_cons,List.sum_cons,List.map_append,sum_append] at ih ⊢
    rw [ih]
    ac_rfl

theorem join_sound (a : ∀ x ∈ xs, extKey x < mid) (b : ∀ y ∈ ys, mid ≤ extKey y)
    (u : GoodSum (xs.length * xs.length) p (pairTotal g xs xs))
    (v : GoodSum (ys.length * ys.length) q (pairTotal g ys ys)) :
    GoodSum ((xs ++ ys).length * (xs ++ ys).length) (p + q)
      (pairTotal g (xs ++ ys) (xs ++ ys)) := by
  have ne : ∀ x ∈ xs, ∀ y ∈ ys, extKey x ≠ extKey y :=
    fun x hx y hy => Nat.ne_of_lt (Nat.lt_of_lt_of_le (a x hx) (b y hy))
  have same : pairTotal g (xs ++ ys) (xs ++ ys) =
      fun i => pairTotal g xs xs i + pairTotal g ys ys i := by
    funext i
    have lhs : pairTotal g (xs ++ ys) (xs ++ ys) i =
        pairTotal g xs (xs ++ ys) i + pairTotal g ys (xs ++ ys) i := by
      unfold pairTotal
      rw [List.map_append, sum_append]
    rw [lhs,append_right,append_right,cross ne,
      cross (fun y hy x hx => (ne x hx y hy).symm), Nat.zero_add,Nat.add_zero]
  rw [same]
  apply (u.add v).weaken
  rw [List.length_append,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

private theorem row_sound (x : Nat) (ys : List Nat)
    (a : ∀ y ∈ ys, extKey x = extKey y ∧ GoodSum 1 (f x y) (g x y)) :
    GoodSum ys.length (rowEval f x ys)
      (fun i => (ys.map fun y => if extKey x = extKey y then g x y i else 0).sum) := by
  induction ys with
  | nil => exact GoodSum.nil
  | cons y ys ih =>
    rw [List.forall_mem_cons] at a
    simp only [List.length_cons,List.map_cons,List.sum_cons,if_pos a.1.1,rowEval]
    rw [Nat.add_comm ys.length 1]
    exact a.1.2.add (ih a.2)

private theorem block_sound (xs ys : List Nat)
    (a : ∀ x ∈ xs, ∀ y ∈ ys, extKey x = extKey y ∧ GoodSum 1 (f x y) (g x y)) :
    GoodSum (xs.length * ys.length) (blockEval f ys xs) (pairTotal g xs ys) := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact GoodSum.nil
  | cons x xs ih =>
    rw [List.forall_mem_cons] at a
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    intro i
    simpa only [pairTotal,List.map_cons,List.sum_cons,blockEval] using
      ((row_sound x ys a.1).add (ih a.2)) i

/-- The checked groups compute the full ordered double sum. The count
bound is the square of the total number of records, including pairs whose
contribution is zero. -/
theorem groups_sound (ok : groupsOK lo hi gs = true)
    (atoms : ∀ x ∈ gs.flatten, ∀ y ∈ gs.flatten, extKey x = extKey y →
      GoodSum 1 (f x y) (g x y)) :
    GoodSum (gs.flatten.length * gs.flatten.length) (groupEval f gs)
      (pairTotal g gs.flatten gs.flatten) := by
  induction gs generalizing lo with
  | nil => exact GoodSum.nil
  | cons zs gs ih =>
    cases zs with
    | nil => simp [groupsOK] at ok
    | cons x zs =>
      obtain ⟨_,_,c,d⟩ := unpack ok
      rw [List.flatten_cons] at atoms ⊢
      have first := block_sound (f:=f) (g:=g) (x::zs) (x::zs) (by
        intro a ha b hb
        have e := (c a ha).2.trans (c b hb).2.symm
        exact ⟨e, atoms a (List.mem_append_left _ ha) b (List.mem_append_left _ hb) e⟩)
      have rest := ih d (fun a ha b hb => atoms a (List.mem_append_right _ ha)
        b (List.mem_append_right _ hb))
      exact join_sound (mid:=extKey x + 1)
        (fun y hy => by rw [(c y hy).2]; exact Nat.lt_succ_self _)
        (fun y hy => (groups_bounds d y hy).2.1) first rest

end Kagome.Certificate.Fast
