import Switch

/-! Block-level permutation checker. A successful check validates every
expanded mask. The route, block counts, and mask expander are untrusted. -/
set_option autoImplicit false
namespace Kagome.Certificate.Fast

def spread (w n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x =>
    let t := 1 <<< k
    let guard := ((1 <<< t)-1) * starts (w*t) (n/t)
    spread w n k ((x ||| (x <<< ((w-1)*t))) &&& guard)

def expand (w n x : Nat) := spread w n n.log2 x * ((1 <<< w)-1)

def within (w n : Nat) : List (Nat × Nat) → Nat → Option Nat
  | [], x => some x
  | (d,s)::ms, x =>
    let m := expand w n s
    if internalOK w n d m then within w n ms (internal w d m x) else none

def cross (w n : Nat) : Nat → List Nat → List Nat → Option (List Nat × List Nat)
  | _, [], [] => some ([],[])
  | s, x::xs, y::ys =>
    let m := expand w n (s &&& ((1 <<< n)-1))
    if maskOK w n m then
      match cross w n (s >>> n) xs ys with
      | none => none
      | some (a,b) => some (mix m x y :: a, mix m y x :: b)
    else none
  | _, _, _ => none

inductive Net where
  | leaf (steps : List (Nat × Nat))
  | split (half pre post : Nat) (left right : Net)

def run (w n : Nat) : Net → List Nat → Option (List Nat)
  | .leaf ms, [x] => (within w n ms x).map fun y => [y]
  | .leaf _, _ => none
  | .split h pre post left right, xs =>
    match cross w n pre (xs.take h) (xs.drop h) with
    | none => none
    | some (a,b) =>
      match run w n left a, run w n right b with
      | some p, some q =>
        match cross w n post p q with
        | some (u,v) => some (u ++ v)
        | none => none
      | _, _ => none

theorem within_perm (w n : Nat) {ms : List (Nat × Nat)} {x y : Nat}
    (h : within w n ms x = some y) : (unpack w n y).Perm (unpack w n x) := by
  induction ms generalizing x with
  | nil => simp [within] at h; rw [h]
  | cons row ms ih =>
    rcases row with ⟨d,s⟩
    simp only [within] at h
    split at h
    next ok => exact (ih h).trans (internal_perm w n d _ x ok)
    next => contradiction

theorem cross_perm (w n : Nat) {s : Nat} {xs ys a b : List Nat}
    (h : cross w n s xs ys = some (a,b)) :
    (decodeBlocks w n a ++ decodeBlocks w n b).Perm
      (decodeBlocks w n xs ++ decodeBlocks w n ys) := by
  induction xs generalizing s ys a b with
  | nil =>
    cases ys with
    | nil => simp [cross] at h; rw [h.1, h.2]
    | cons => simp [cross] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [cross] at h
    | cons y ys =>
      simp only [cross] at h
      split at h
      next ok =>
        split at h
        next => contradiction
        next p q hc =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          have h1 := mix_perm w n _ x y ok
          have h2 := ih hc
          apply List.perm_iff_count.mpr
          intro z
          have c1 := List.perm_iff_count.mp h1 z
          have c2 := List.perm_iff_count.mp h2 z
          simp only [decodeBlocks,List.flatMap_cons,List.count_append] at c1 c2 ⊢
          omega
      next => contradiction

theorem run_perm (w n : Nat) {net : Net} {xs ys : List Nat}
    (h : run w n net xs = some ys) :
    (decodeBlocks w n ys).Perm (decodeBlocks w n xs) := by
  induction net generalizing xs ys with
  | leaf ms =>
    match xs with
    | [] => simp [run] at h
    | _::_::_ => simp [run] at h
    | [x] =>
      simp only [run, Option.map_eq_some_iff] at h
      obtain ⟨y,ok,rfl⟩ := h
      simpa [decodeBlocks] using within_perm w n ok
  | split k pre post left right ih1 ih2 =>
    simp only [run] at h
    split at h
    next => contradiction
    next a b hc =>
      split at h
      next p q hl hr =>
        split at h
        next u v hf =>
          obtain rfl := Option.some.inj h
          have h1 := cross_perm w n hc
          have h2 := (ih1 hl).append (ih2 hr)
          have h3 := cross_perm w n hf
          have hp := h3.trans (h2.trans h1)
          simpa only [decodeBlocks, ← List.flatMap_append, List.take_append_drop] using hp
        next => contradiction
      next => contradiction

theorem certify (w n : Nat) (net : Net) (xs ys : List Nat)
    (h : (run w n net xs == some ys) = true) :
    (decodeBlocks w n xs).Perm (decodeBlocks w n ys) :=
  (run_perm w n (eq_of_beq h)).symm

end Kagome.Certificate.Fast
