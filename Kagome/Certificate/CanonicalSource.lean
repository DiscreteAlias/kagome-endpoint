import Kagome.Certificate.CanonicalAsc
import Kagome.Certificate.CanonicalKeys

/-!
Extract keys in place from the original 125-bit rows. Padded blocks
and repacking into wider groups of lanes preserve all nonzero entries.
This links a separately checked permutation to the embedded trial state.
-/
set_option autoImplicit false
namespace Kagome.Certificate.Packed
open Fast

def keyBlock (n x : Nat) :=
  Nat.land (Nat.shiftRight x 21) (Nat.mul 20282409603651670423947251286015 (starts 125 n))

private theorem keyMask (n : Nat) :
    (2^104-1) * starts 125 (n+1) =
      2^104-1 + 2^125 * ((2^104-1) * starts 125 n) := by
  rw [starts_step _ _ (by decide), Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

private theorem keyBlock_step (n x : Nat) :
    keyBlock (n+1) x % 2^125 = fastKey (x &&& (2^125-1)) ∧
    keyBlock (n+1) x >>> 125 = keyBlock n (x >>> 125) := by
  change ((x >>> 21) &&& ((2^104-1) * starts 125 (n+1))) % 2^125 =
      (x &&& (2^125-1)) >>> 21 ∧
    ((x >>> 21) &&& ((2^104-1) * starts 125 (n+1))) >>> 125 =
      ((x >>> 125 >>> 21) &&& ((2^104-1) * starts 125 n))
  have small : 2^104-1 < (2:Nat)^125 := by decide
  rw [keyMask, Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  constructor
  case right =>
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow (2^104-1 + _),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt small, Nat.zero_add,
      ← Nat.shiftRight_add, ← Nat.shiftRight_add]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (show (2:Nat)^104 ∣ 2^125 from Nat.pow_dvd_pow 2 (by decide)),
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_mul_right_div_self x (2^21) (2^104)).symm

private theorem keyBlock_eq (n x : Nat) :
    unpack 125 n (keyBlock n x) = (blockWords n x).map fastKey := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [unpack, Nat.shiftLeft_eq, Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
      (keyBlock_step n x).1,(keyBlock_step n x).2,ih,blockWords,List.map_cons]
    rfl

private theorem unpack_mod (w n x y : Nat) (h : x % 2^(w*n) = y % 2^(w*n)) :
    unpack w n x = unpack w n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (w*n) w, Nat.pow_add] at h
    have hlo := congrArg (· % (2^w)) h
    have hhi := congrArg (· / (2^w)) h
    dsimp only at hlo hhi
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),
        Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)] at hlo
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self,
        ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow] at hhi
    rw [unpack, unpack, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
        Nat.and_two_pow_sub_one_eq_mod, hlo, ih _ _ hhi]

private theorem unpack_zero (w n : Nat) : (unpack w n 0).filter (· != 0) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unpack,ih]

private theorem keyBlock_small (n x : Nat) : keyBlock n x < 2^(125*n) := by
  induction n generalizing x with
  | zero => simp [keyBlock,starts]
            exact Nat.and_zero _
  | succ n ih =>
    have next := ih (x >>> 125)
    rw [← (keyBlock_step n x).2, Nat.shiftRight_eq_div_pow,
      Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)] at next
    rw [Nat.mul_succ, Nat.pow_add]
    exact next

private theorem keyBlock_pad {n : Nat} (hn : n ≤ 16) (x : Nat) :
    (unpack 125 16 (keyBlock n x)).filter (· != 0) =
      ((blockWords n x).map fastKey).filter (· != 0) := by
  have eq := unpack_append 125 n (16-n) (keyBlock n x)
  rw [Nat.add_sub_of_le hn] at eq
  rw [eq,List.filter_append,Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (keyBlock_small n x),unpack_zero,List.append_nil,keyBlock_eq]

def Tree.sized : Tree → Bool
  | .leaf b => Nat.ble b.leftover 16
  | .append a b => a.sized && b.sized

def Tree.keyblocks : Tree → List Nat
  | .leaf b => b.words.map (keyBlock 16) ++ [keyBlock b.leftover b.last]
  | .append a b => a.keyblocks ++ b.keyblocks

private theorem full_eq (xs : List Nat) :
    decodeBlocks 125 16 (xs.map (keyBlock 16)) = (decodeFull xs).map fastKey := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold decodeBlocks decodeFull at *
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,keyBlock_eq,ih,List.map_append]

private theorem tree_eq (t : Tree) (ht : t.sized = true) :
    (decodeBlocks 125 16 t.keyblocks).filter (· != 0) =
      (t.rows.map fastKey).filter (· != 0) := by
  induction t with
  | leaf b =>
    rw [Tree.sized,Nat.ble_eq] at ht
    rw [Tree.keyblocks, Tree.rows, Batch.rows, List.map_append, List.filter_append]
    have aux (x : Nat) (xs : List Nat) : decodeBlocks 125 16 (xs ++ [x]) =
      decodeBlocks 125 16 xs ++ unpack 125 16 x := by simp [decodeBlocks]
    rw [aux,List.filter_append,full_eq,keyBlock_pad ht]
  | append a b ha hb =>
    rw [Tree.sized,Bool.and_eq_true] at ht
    rw [Tree.keyblocks, Tree.rows, List.map_append, List.filter_append]
    simp only [decodeBlocks, List.flatMap_append, List.filter_append] at *
    rw [ha ht.1,hb ht.2]

private def joinPair (k a b : Nat) : Nat := Nat.add (Nat.mod a (2^k)) (Nat.shiftLeft b k)

private theorem pair_unpack (w n a b : Nat) :
    unpack w (n+n) (joinPair (w*n) a b) = unpack w n a ++ unpack w n b := by
  have s : a % 2^(w*n) < 2^(w*n) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have l : unpack w n (joinPair (w*n) a b) = unpack w n a := by
    apply unpack_mod
    change (a % 2^(w*n) + (b <<< (w*n))) % 2^(w*n) = _
    rw [Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt s]
  have r : joinPair (w*n) a b >>> (w*n) = b := by
    change (a % 2^(w*n) + (b <<< (w*n))) >>> (w*n) = _
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt s,Nat.zero_add]
  rw [unpack_append,l,r]

private def joinPairs (k : Nat) : List Nat → List Nat
  | [] => []
  | [x] => [joinPair k x 0]
  | x::y::xs => joinPair k x y :: joinPairs k xs

private theorem pair_decode (w n : Nat) (xs : List Nat) :
    (decodeBlocks w (n+n) (joinPairs (w*n) xs)).filter (· != 0) =
      (decodeBlocks w n xs).filter (· != 0) := by
  induction xs using joinPairs.induct with
  | case1 => rfl
  | case2 x => simp [joinPairs,decodeBlocks,pair_unpack,unpack_zero]
  | case3 x y xs ih =>
    simp only [joinPairs,decodeBlocks,List.flatMap_cons,pair_unpack,List.filter_append] at *
    rw [ih,List.append_assoc]

private theorem padding_eq (w n z : Nat) :
    (decodeBlocks w n (List.replicate z 0)).filter (· != 0) = [] := by
  induction z with
  | zero => rfl
  | succ z ih =>
    unfold decodeBlocks at *
    rw [List.replicate_succ,List.flatMap_cons,List.filter_append,unpack_zero,ih]
    rfl

def source (t : Tree) (z : Nat) : List Nat :=
  joinPairs 16000 (joinPairs 8000 (joinPairs 4000 (joinPairs 2000
    (t.keyblocks ++ List.replicate z 0))))

private theorem pos {w : Nat} (h : shape w = true) : fastKey w ≠ 0 := by
  intro zero
  have hn := (shape_spec h).2.2.1
  change 1 ≤ fastKey w &&& 127 at hn
  rw [zero,Nat.zero_and] at hn
  omega

theorem source_eq {t : Tree} (sz : t.sized = true) (ok : t.shaped = true) (z : Nat) :
    (decodeBlocks 125 256 (source t z)).filter (· != 0) = t.rows.map fastKey := by
  rw [source,pair_decode 125 128,pair_decode 125 64,pair_decode 125 32,pair_decode 125 16]
  have split (xs ys : List Nat) : decodeBlocks 125 16 (xs ++ ys) =
      decodeBlocks 125 16 xs ++ decodeBlocks 125 16 ys := List.flatMap_append
  rw [split,List.filter_append,padding_eq,List.append_nil,tree_eq t sz]
  apply List.filter_eq_self.mpr
  intro a ha
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
  exact bne_iff_ne.mpr (pos ((treeShape t).mp ok w hw))

theorem unique_of_route {t : Tree} {z n : Nat} {xs ys : List Nat}
    (sz : t.sized = true) (ok : t.shaped = true) (eq : source t z = xs)
    (route : (decodeBlocks 125 256 xs).Perm (decodeBlocks 125 256 ys))
    (sorted : ascending 125 256 n ys = true) :
    (Replay.decoded t).Pairwise (fun u v => u.tokens ≠ v.tokens) := by
  apply unique_of_keys ok
  rw [← source_eq sz ok z,eq]
  exact (route.filter (· != 0)).nodup_iff.mpr (ascending_sound (by decide) sorted)

end Kagome.Certificate.Packed
