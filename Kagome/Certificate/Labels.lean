import Kagome.Certificate.Readback

/-! Score one per changed ring, zero for a pad or a bridge, and
eight for an invalid label. Thus score at most five excludes bad labels. -/
namespace Kagome.Certificate.Packed

def tag : Nat → Nat := nibble
  7150830895969385119772813332376451267988995104315943134785899436651607482452947761758390307326071797049371879257586054619399113374311060292278644875792656

theorem tag_table : ∀ j : Fin 128, tag j.val =
    if j.val = 0 then 0 else if j.val < 64 then 1 else if j.val ≤ 66 then 0 else 8 := by
  decide +kernel

def score (w : Nat) : Nat :=
  Nat.add
    (Nat.add (Nat.add (tag (label w 0)) (tag (label w 1)))
             (Nat.add (tag (label w 2)) (tag (label w 3))))
    (Nat.add (Nat.add (tag (label w 4)) (tag (label w 5)))
             (Nat.add (tag (label w 6)) (tag (label w 7))))

def legal (w : Nat) := Nat.ble (score w) 5

def fullLegal : List Nat → Bool
  | [] => true
  | x::xs => blockOK legal 16 x && fullLegal xs

def Tree.legal : Tree → Bool
  | .leaf b => fullLegal b.words && blockOK Packed.legal b.leftover b.last
  | .append a b => a.legal && b.legal

theorem legal_join {a b : Tree} (ha : a.legal = true) (hb : b.legal = true) :
    (Tree.append a b).legal = true :=
  (Bool.and_eq_true _ _).mpr ⟨ha,hb⟩

end Kagome.Certificate.Packed
