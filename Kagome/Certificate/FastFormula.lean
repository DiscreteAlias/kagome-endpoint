import Kagome.Certificate.FastTotal

/-! Certified reconstruction at all lattice displacements, including those
absent from the displayed table. The zero digit is a sum of magnitudes, so
cancellation can never hide a nonzero term outside the thirteen slots. -/
set_option autoImplicit false
namespace Kagome.Certificate.Fast
open Exterior

structure Channels : Prop where
  cyc : Channel 0 0 0 .cycle
  cre : ∀ s : Fin 6, Channel (1+s.val) (s.val+1) 0 (.create s.val)
  rad : ∀ s : Fin 6, Channel (7+s.val) (s.val+1) (s.val+1) (.radial s.val)

def kin (p : Nat) (z : Pos) := pull (digits p) 0 .cycle z
def hop (p : Nat) (z : Pos) :=
  (sides.map fun s => pull (digits p) (1+s) (.create s) z).sum
def den (p : Nat) (z : Pos) :=
  (sides.map fun s => pull (digits p) (7+s) (.radial s) z).sum

def pointCheck (p : Nat) (ds : Table) (z : Pos) : Bool :=
  kin p z == expected ds Columns.ringKinetic z &&
  hop p z == expected ds Columns.radialHopping z &&
  den p z == expected ds Columns.radialDensity z

def grid : List Pos := (List.range 13).map fun i => inv (unidx i)
def checked (p : Nat) (ds : Table) : Bool :=
  digits p 0 == 0 && grid.all (pointCheck p ds) && ds.all (fun e => decide (e.1 ∈ grid))

theorem opposite_in : ∀ z ∈ grid, z.opposite ∈ grid := by decide +kernel

private theorem outside {z : Pos} (hz : z ∉ grid) : slot z = 13 := by
  apply Classical.byContradiction
  intro h
  have h' := slot_inv z h
  exact hz (List.mem_map.mpr ⟨slot z,List.mem_range.mpr h'.1,h'.2⟩)

private theorem point_outside (p : Nat) (ds : Table) (z : Pos)
    (hd : ∀ e ∈ ds, e.1 ∈ grid) (hz : z ∉ grid) : pointCheck p ds z = true := by
  have h' : z.opposite ∉ grid := by
    intro h
    apply hz
    simpa [Pos.opposite] using opposite_in z.opposite h
  have h : ds.find? (fun e => e.1 == z) = none := by
    apply List.find?_eq_none.mpr
    intro e he
    simp only [beq_iff_eq]
    intro eq
    exact hz (eq ▸ hd e he)
  simp [pointCheck,kin,hop,den,sides,pull,peek,outside hz,outside h',expected,h]

theorem checked_at {p : Nat} {ds : Table} (h : checked p ds = true) (z : Pos) :
    digits p 0 = 0 ∧ kin p z = expected ds Columns.ringKinetic z ∧
    hop p z = expected ds Columns.radialHopping z ∧ den p z = expected ds Columns.radialDensity z := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  have v : pointCheck p ds z = true := by
    by_cases m : z ∈ grid
    · exact h.1.2 z m
    · exact point_outside p ds z h.2 m
  simp only [pointCheck,Bool.and_eq_true,beq_iff_eq] at v
  exact ⟨h.1.1,v.1.1,v.1.2,v.2⟩

private theorem side_bound : ∀ s ∈ sides, s < 6 := by decide +kernel

theorem exact_formula {t : Packed.Tree} {ds : Table} {xs : List Nat} {p : Nat}
    (matrices : Channels)
    (valid : ∀ r ∈ Replay.decoded t, Replay.Canonical Local.sparseTables.weights r)
    (perm : (t.rows.flatMap codes).Perm xs) (hn : xs.length * xs.length < 2^48)
    (result : GoodSum (xs.length * xs.length) p (pairTotal contrib xs xs))
    (values : checked p ds = true) : Formula t ds := by
  rw [stream_codes] at perm
  have hd := recover perm hn result
  intro z
  obtain ⟨zero,k,h,d⟩ := checked_at values z
  rw [hd] at zero
  have all (c a b : Nat) (op : Bond) (ch : Channel c a b op) :=
    bilinear_sum ch _ (fun _ he => fits valid he) z zero
  refine ⟨Eq.trans ?_ k,Eq.trans ?_ h,Eq.trans ?_ d⟩
  · rw [kin,hd,all _ _ _ _ matrices.cyc,pick_rings]
    rfl
  · rw [hop,hd,hopping]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    have h₁ := side_bound s hs
    rw [all _ _ _ _ (matrices.cre ⟨s,h₁⟩),pick_rings,pick_ends _ s h₁]
  · rw [den,hd,density]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    have h₁ := side_bound s hs
    rw [all _ _ _ _ (matrices.rad ⟨s,h₁⟩),pick_ends _ s h₁]

end Kagome.Certificate.Fast
