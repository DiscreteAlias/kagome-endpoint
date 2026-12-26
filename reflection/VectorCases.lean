import VectorData
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
set_option Elab.async false
set_option profiler true
namespace Kagome.Certificate.Fast.Linear

def Cert (s b : Nat) : Prop :=
  ∀ r : Fin 8, table (8 * (8*b+r.val) + s) = packed s (8*b+r.val)
noncomputable instance (s b : Nat) : Decidable (Cert s b) := by
  unfold Cert
  infer_instance

theorem check0_0 : Cert 0 0 := by decide +kernel
theorem check0_1 : Cert 0 1 := by decide +kernel
theorem check0_2 : Cert 0 2 := by decide +kernel
theorem check0_3 : Cert 0 3 := by decide +kernel
theorem check0_4 : Cert 0 4 := by decide +kernel
theorem check0_5 : Cert 0 5 := by decide +kernel
theorem check0_6 : Cert 0 6 := by decide +kernel
theorem check0_7 : Cert 0 7 := by decide +kernel
theorem check1_0 : Cert 1 0 := by decide +kernel
theorem check1_1 : Cert 1 1 := by decide +kernel
theorem check1_2 : Cert 1 2 := by decide +kernel
theorem check1_3 : Cert 1 3 := by decide +kernel
theorem check1_4 : Cert 1 4 := by decide +kernel
theorem check1_5 : Cert 1 5 := by decide +kernel
theorem check1_6 : Cert 1 6 := by decide +kernel
theorem check1_7 : Cert 1 7 := by decide +kernel
theorem check2_0 : Cert 2 0 := by decide +kernel
theorem check2_1 : Cert 2 1 := by decide +kernel
theorem check2_2 : Cert 2 2 := by decide +kernel
theorem check2_3 : Cert 2 3 := by decide +kernel
theorem check2_4 : Cert 2 4 := by decide +kernel
theorem check2_5 : Cert 2 5 := by decide +kernel
theorem check2_6 : Cert 2 6 := by decide +kernel
theorem check2_7 : Cert 2 7 := by decide +kernel
theorem check3_0 : Cert 3 0 := by decide +kernel
theorem check3_1 : Cert 3 1 := by decide +kernel
theorem check3_2 : Cert 3 2 := by decide +kernel
theorem check3_3 : Cert 3 3 := by decide +kernel
theorem check3_4 : Cert 3 4 := by decide +kernel
theorem check3_5 : Cert 3 5 := by decide +kernel
theorem check3_6 : Cert 3 6 := by decide +kernel
theorem check3_7 : Cert 3 7 := by decide +kernel
theorem check4_0 : Cert 4 0 := by decide +kernel
theorem check4_1 : Cert 4 1 := by decide +kernel
theorem check4_2 : Cert 4 2 := by decide +kernel
theorem check4_3 : Cert 4 3 := by decide +kernel
theorem check4_4 : Cert 4 4 := by decide +kernel
theorem check4_5 : Cert 4 5 := by decide +kernel
theorem check4_6 : Cert 4 6 := by decide +kernel
theorem check4_7 : Cert 4 7 := by decide +kernel
theorem check5_0 : Cert 5 0 := by decide +kernel
theorem check5_1 : Cert 5 1 := by decide +kernel
theorem check5_2 : Cert 5 2 := by decide +kernel
theorem check5_3 : Cert 5 3 := by decide +kernel
theorem check5_4 : Cert 5 4 := by decide +kernel
theorem check5_5 : Cert 5 5 := by decide +kernel
theorem check5_6 : Cert 5 6 := by decide +kernel
theorem check5_7 : Cert 5 7 := by decide +kernel
theorem check6_0 : Cert 6 0 := by decide +kernel
theorem check6_1 : Cert 6 1 := by decide +kernel
theorem check6_2 : Cert 6 2 := by decide +kernel
theorem check6_3 : Cert 6 3 := by decide +kernel
theorem check6_4 : Cert 6 4 := by decide +kernel
theorem check6_5 : Cert 6 5 := by decide +kernel
theorem check6_6 : Cert 6 6 := by decide +kernel
theorem check6_7 : Cert 6 7 := by decide +kernel

end Kagome.Certificate.Fast.Linear
