import Network

/-!
Large routes can be checked independently by columns and by rows. Appending
the columns preserves the entire permutation, since flattening the combined
rows only interleaves the two flattened matrices.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Fast

variable {w n : Nat} {a b c d : List (List Nat)}

def mergeCols (a b : List (List Nat)) := List.zipWith (· ++ ·) a b

theorem mergeCols_perm (h : a.length = b.length) :
    (mergeCols a b).flatten.Perm (a.flatten ++ b.flatten) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [mergeCols]
    | cons => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      apply List.perm_iff_count.mpr
      intro z
      have h1 := List.perm_iff_count.mp (ih h) z
      simp only [mergeCols, List.zipWith_cons_cons,List.flatten_cons,List.count_append] at h1 ⊢
      omega

def GridPerm (w n : Nat) (a b : List (List Nat)) :=
  (decodeBlocks w n a.flatten).Perm (decodeBlocks w n b.flatten)

theorem GridPerm.join (ab : GridPerm w n a b) (cd : GridPerm w n c d)
    (ac : a.length = c.length) (bd : b.length = d.length) :
    GridPerm w n (mergeCols a c) (mergeCols b d) := by
  have src := (mergeCols_perm ac).flatMap_right (unpack w n)
  have dst := (mergeCols_perm bd).flatMap_right (unpack w n)
  rw [List.flatMap_append] at src dst
  exact src.trans ((List.Perm.append ab cd).trans dst.symm)

theorem GridPerm.finish {x y : List Nat} (h : GridPerm w n a b)
    (hx : (x == a.flatten) = true) (hy : (y == b.flatten) = true) :
    (decodeBlocks w n x).Perm (decodeBlocks w n y) := by
  rw [eq_of_beq hx, eq_of_beq hy]
  exact h


def slices (width : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | k+1, xs => xs.take width :: slices width k (xs.drop width)

def columns (rows width offset size : Nat) (xs : List Nat) : List (List Nat) :=
  (slices width rows xs).map fun z => (z.drop offset).take size

def RowPerm (w n : Nat) (a b : List Nat) :=
  (decodeBlocks w n a).Perm (decodeBlocks w n b)

theorem RowPerm.join {x y z t : List Nat} (p : RowPerm w n x y) (q : RowPerm w n z t) :
    RowPerm w n (x ++ z) (y ++ t) := by
  simp only [RowPerm, decodeBlocks, List.flatMap_append]
  exact List.Perm.append p q


variable {rows width offset size t : Nat} {x y : List Nat}

theorem columns_merge (rows width offset size t : Nat) (x : List Nat) :
    mergeCols (columns rows width offset size x)
        (columns rows width (offset+size) t x) =
      columns rows width offset (size+t) x := by
  unfold columns
  generalize slices width rows x = ls
  induction ls with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, mergeCols, List.zipWith_cons_cons] at ih ⊢
    rw [ih, List.take_add, List.drop_drop]

theorem columns_full (rows width : Nat) (x : List Nat) :
    (columns rows width 0 width x).flatten = x.take (width*rows) := by
  induction rows generalizing x with
  | zero => simp [columns,slices]
  | succ r ih =>
    rw [columns, slices,List.map_cons,List.flatten_cons]
    simp only [List.drop_zero,List.take_take,Nat.min_self]
    change _ ++ (columns r width 0 width (x.drop width)).flatten = _
    rw [ih, Nat.mul_succ, Nat.add_comm (width*r) width, List.take_add]

def ColumnPerm (w n rows width offset size : Nat) (x y : List Nat) :=
  GridPerm w n (columns rows width offset size x) (columns rows width offset size y)

theorem ColumnPerm.join (a : ColumnPerm w n rows width offset size x y)
    (b : ColumnPerm w n rows width (offset+size) t x y) :
    ColumnPerm w n rows width offset (size+t) x y := by
  have p := GridPerm.join a b (by simp [columns]) (by simp [columns])
  rw [columns_merge, columns_merge] at p
  exact p

theorem ColumnPerm.finish (p : ColumnPerm w n rows width 0 width x y)
    (hx : x.length ≤ width*rows) (hy : y.length ≤ width*rows) :
    (decodeBlocks w n x).Perm (decodeBlocks w n y) := by
  rw [ColumnPerm,GridPerm,columns_full,columns_full,List.take_of_length_le hx,
       List.take_of_length_le hy] at p
  exact p

end Kagome.Certificate.Fast
