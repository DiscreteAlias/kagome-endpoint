import VectorCases
set_option maxHeartbeats 4000000
namespace Kagome.Certificate.Fast.Linear
private theorem allChecked (s b : Nat) (hs : s < 7) (hb : b < 8) : Cert s b := by
  have a : ∀ x : Fin 7, x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 := by decide +kernel
  have d : ∀ x : Fin 8, x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 := by decide +kernel
  have e := a ⟨s,hs⟩
  have f := d ⟨b,hb⟩
  dsimp only at e f
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0_0
  · exact check0_1
  · exact check0_2
  · exact check0_3
  · exact check0_4
  · exact check0_5
  · exact check0_6
  · exact check0_7
  · exact check1_0
  · exact check1_1
  · exact check1_2
  · exact check1_3
  · exact check1_4
  · exact check1_5
  · exact check1_6
  · exact check1_7
  · exact check2_0
  · exact check2_1
  · exact check2_2
  · exact check2_3
  · exact check2_4
  · exact check2_5
  · exact check2_6
  · exact check2_7
  · exact check3_0
  · exact check3_1
  · exact check3_2
  · exact check3_3
  · exact check3_4
  · exact check3_5
  · exact check3_6
  · exact check3_7
  · exact check4_0
  · exact check4_1
  · exact check4_2
  · exact check4_3
  · exact check4_4
  · exact check4_5
  · exact check4_6
  · exact check4_7
  · exact check5_0
  · exact check5_1
  · exact check5_2
  · exact check5_3
  · exact check5_4
  · exact check5_5
  · exact check5_6
  · exact check5_7
  · exact check6_0
  · exact check6_1
  · exact check6_2
  · exact check6_3
  · exact check6_4
  · exact check6_5
  · exact check6_6
  · exact check6_7

theorem tableValid : Valid table := by
  intro s k hs hk
  have a := allChecked s (k/8) hs (by omega) ⟨k%8,by omega⟩
  dsimp only at a
  rw [show 8*(k/8)+k%8 = k by omega] at a
  exact a
#print axioms tableValid
end Kagome.Certificate.Fast.Linear
