import Kagome.Endpoint.TileEnergy

/-!
Each closed sheet determines a concrete packet on a finite spin support.
All scales in the two energy identities refer to the same state. The
normalized patch needs only a positive side and positive sheet norm.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint
open Certificate RingGeometry Variational Filter Topology
namespace Tile
variable {s : Sheet}

def realize (h : ExactColumns s) (k : ℕ) : RowRealization s.tree k where
  C := centres (chart s k)
  S := support (chart s k) (rim s k)
  p := physical s k
  scale := scale (chart s k)
  pos := scale_pos _
  mono := mono _
  cover := cover (domain_internal _ _)
  supported := packet_on _ _
  sector := packet_sector (canonical h) k
  norm := norm_exact h k
  hopping := by simpa only [zero_mul,add_zero] using energy_exact h k 0
  density := by
    have one := energy_exact h k 1
    have zero := energy_exact h k 0
    rw [one_mul,mul_add] at one
    rw [zero_mul,add_zero] at zero
    rw [mul_sub,one,zero,add_sub_cancel_left]

def realize_sheet (h : ExactColumns s) (k : ℕ) : PacketRealization s k :=
  (realize h k).packet h

def patch (h : ExactColumns s) (hd : 0 < s.D) {k : ℕ} (hk : 0 < k) (Δ : ℝ) :
    Patch 1 Δ (packetPrice s Δ k) :=
  (realize_sheet h k).patch hd hk Δ

theorem from_sheet (h : ExactColumns s) (hd : 0 < s.D) {Δ : ℝ} (hΔ : -(1/2) ≤ Δ) :
    bulkWidth Δ ≤ ε 1 Δ ∧ ε 1 Δ ≤ price s Δ :=
  upper_from_packets hΔ hd (Eventually.of_forall fun k => ⟨realize_sheet h k⟩)

/-- Every fixed packet fits all sufficiently large compatible tori. -/
theorem periodic_from_sheet (h : ExactColumns s) (hd : 0 < s.D) {k : ℕ} (hk : 0 < k) (Δ : ℝ) :
    ∀ᶠ n in atTop, packetPrice s Δ k ∈ periodic n 1 Δ :=
  (patch h hd hk Δ).eventually_periodic

end Tile
end Kagome.Endpoint
