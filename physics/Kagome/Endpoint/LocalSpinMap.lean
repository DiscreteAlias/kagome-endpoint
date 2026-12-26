import Kagome.Endpoint.Convergence

/-!
The grid uses directed edges on pairs of finite coordinates. The spin
Hamiltonian uses three labels on pairs of residues, with the second and
third labels anchored at a different corner. The identifications below
include the orientation change for the two species of elementary face.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.LocalSpin
open Finset Localization
open Kagome.Fixed.Projection.Torus
open Variational (Sq ex ey)
open Plateau (Spins Cells first second)
variable {M k : ℕ} [NeZero M]

def vertex (M : ℕ) [NeZero M] : Vertex M ≃ Sq M where
  toFun x := (x.1.val,x.2.val)
  invFun x := (⟨x.1.val,x.1.val_lt⟩,⟨x.2.val,x.2.val_lt⟩)
  left_inv x := Prod.ext (Fin.ext (ZMod.val_natCast_of_lt x.1.isLt))
    (Fin.ext (ZMod.val_natCast_of_lt x.2.isLt))
  right_inv x := Prod.ext (ZMod.natCast_zmod_val x.1) (ZMod.natCast_zmod_val x.2)

theorem vertex_apply (x : Vertex M) : vertex M x = ((x.1.val : ZMod M),(x.2.val : ZMod M)) := rfl

omit [NeZero M] in
private theorem step_cast (x : Fin M) : ((step x).val : ZMod M) = x.val + 1 := by
  unfold step
  split
  · simp
  · rw [← Nat.cast_add_one, show x.val + 1 = M by omega, ZMod.natCast_self]
    simp

omit [NeZero M] in
private theorem back_cast (x : Fin M) : ((back x).val : ZMod M) = x.val - 1 := by
  rw [eq_sub_iff_add_eq, ← step_cast, step_back]

theorem vertex_east (x : Vertex M) : vertex M (east x) = vertex M x + ex M := by
  apply Prod.ext <;> simp [vertex_apply, east, ex, step_cast]

theorem vertex_north (x : Vertex M) : vertex M (north x) = vertex M x + ey M := by
  apply Prod.ext <;> simp [vertex_apply, north, ey, step_cast]

theorem vertex_west (x : Vertex M) : vertex M (west x) = vertex M x - ex M := by
  apply Prod.ext <;> simp [vertex_apply, west, ex, back_cast]

theorem vertex_south (x : Vertex M) : vertex M (south x) = vertex M x - ey M := by
  apply Prod.ext <;> simp [vertex_apply, south, ey, back_cast]

def site (M : ℕ) [NeZero M] : Edge M ≃ Spins (Sq M) where
  toFun
    | (x,.east) => .inl (vertex M x)
    | (x,.south) => .inr (.inl (vertex M x - ey M))
    | (x,.northwest) => .inr (.inr (vertex M x - ex M))
  invFun
    | .inl x => ((vertex M).symm x,.east)
    | .inr (.inl x) => ((vertex M).symm (x + ey M),.south)
    | .inr (.inr x) => ((vertex M).symm (x + ex M),.northwest)
  left_inv := by rintro ⟨x,d⟩; cases d <;> simp
  right_inv := by rintro (x|x|x) <;> simp

theorem site_source (e : Edge M) :
    Plateau.source (ex M) (ey M) (site M e) = vertex M e.1 := by
  rcases e with ⟨x,d⟩
  cases d <;> simp [site, Plateau.source]

theorem site_target (e : Edge M) :
    Plateau.target (ex M) (ey M) (site M e) = vertex M (endpoint e) := by
  rcases e with ⟨x,d⟩
  cases d <;> simp [site, Plateau.target, endpoint, vertex_east, vertex_north, vertex_south, vertex_west]

def face (M : ℕ) [NeZero M] : Face M ≃ Cells (Sq M) where
  toFun
    | (x,true) => (vertex M x,false)
    | (x,false) => (vertex M x - ey M,true)
  invFun
    | (x,true) => ((vertex M).symm (x + ey M),false)
    | (x,false) => ((vertex M).symm x,true)
  left_inv := by rintro ⟨x,d⟩; cases d <;> simp
  right_inv := by rintro ⟨x,d⟩; cases d <;> simp

theorem boundary_iff (v : Face M) (e : Edge M) :
    boundary v e ↔ site M e = first (ey M) (face M v) ∨
      site M e = second (ex M) (face M v) ∨ site M e = Plateau.third (face M v) := by
  unfold boundary
  simp only [← (site M).injective.eq_iff (a := e)]
  rcases v with ⟨x,d⟩
  cases d <;> simp [first, second, Plateau.third, face, site, vertex_east, vertex_south,
    vertex_north, sub_add_eq_add_sub, add_sub_cancel_right,
    show vertex M x + ex M - ey M - ex M = vertex M x - ey M by abel]

def occupied (M : ℕ) : Sample M ≃ Finset (Edge M) where
  toFun s := univ.filter fun e => s e = true
  invFun t := fun e => decide (e ∈ t)
  left_inv s := by ext e; simp
  right_inv t := by ext e; simp

def sample (M : ℕ) [NeZero M] : Sample M ≃ Finset (Spins (Sq M)) :=
  (occupied M).trans (site M).finsetCongr

theorem site_mem (s : Sample M) (e : Edge M) : site M e ∈ sample M s ↔ s e = true := by
  simp [sample, Equiv.finsetCongr_apply, mem_map_equiv, occupied]

theorem sample_card (s : Sample M) : (sample M s).card = occupation s := by
  simp [sample, Equiv.finsetCongr_apply, occupied, occupation]

def decode (ξ : Wave M) : Spin.State (Spins (Sq M)) := fun t => ξ ((sample M).symm t)

def encode (p : Spin.State (Spins (Sq M))) : Wave M := fun s => p (sample M s)

@[simp] theorem decode_encode (p : Spin.State (Spins (Sq M))) : decode (encode p) = p := by
  funext t
  simp [decode, encode]

@[simp] theorem encode_decode (ξ : Wave M) : encode (decode ξ) = ξ := by
  funext s
  simp [decode, encode]

theorem decode_mass (ξ : Wave M) : Spin.mass (decode ξ) = mass ξ := by
  simp only [Spin.mass, mass, decode, Complex.sq_norm]
  exact (sample M).symm.sum_comp (fun s => Complex.normSq (ξ s))

theorem encode_mass (p : Spin.State (Spins (Sq M))) : mass (encode p) = Spin.mass p := by
  rw [← decode_mass, decode_encode]

theorem decode_sector (ξ : Wave M) (h : Sector k ξ) : Spin.Sector k (decode ξ) := by
  intro t ht
  let s := (sample M).symm t
  have hk : (occupation s : ℂ) ≠ k := by
    have hn : occupation s ≠ k := by simpa [← sample_card, s] using ht
    exact_mod_cast hn
  exact (mul_eq_mul_right_iff.mp (h s)).resolve_left hk

theorem encode_sector (p : Spin.State (Spins (Sq M))) (h : Spin.Sector k p) :
    Sector k (encode p) := by
  intro s
  rw [encode, ← sample_card]
  by_cases hk : (sample M s).card = k
  · rw [hk]
  · rw [h _ hk, mul_zero, mul_zero]

end Kagome.Endpoint.LocalSpin
