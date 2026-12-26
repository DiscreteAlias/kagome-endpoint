import Kagome.Endpoint.Bounds

/-!
A periodic certificate must supply the two full-space matrix element
identities. Coordinate injectivity in the bounded windows is proved here.
The conclusion applies to the same whole-space finite width as in Width.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint
open Variational Spin Certificate

namespace Window

def box (r : ℕ) (z : Pos) : Prop := z.x.natAbs ≤ r ∧ z.y.natAbs ≤ r

theorem fine {p : Pos} (hx : 0 ≤ p.x ∧ p.x ≤ 4) (hy : p.y.natAbs ≤ 4) :
    box 12 p.fine := by
  simp only [box, Pos.fine]
  omega

theorem active {p d : Pos} (h : box 12 p) (hd : box 2 d) : box 14 (p.plus d) := by
  unfold box at *
  simp only [Pos.plus]
  omega

theorem spectator {p a : Pos} (h : box 12 p) (ha : box 14 a) : box 26 (p.minus a) := by
  unfold box at *
  simp only [Pos.minus]
  omega

def reduce (L : ℕ) (p : Pos) : Sq L := (p.x,p.y)

theorem unalias {L r : ℕ} (hL : 2*r < L) {p q : Pos}
    (hp : box r p) (hq : box r q) (eq : reduce L p = reduce L q) : p = q := by
  have scalar {i j : ℤ} (a : i.natAbs ≤ r) (b : j.natAbs ≤ r)
      (e : (i:ZMod L) = (j:ZMod L)) : i = j := by
    have e' : ((i+r:ℤ) : ZMod L) = ((j+r:ℤ) : ZMod L) := by push_cast; rw [e]
    have h := (ZMod.intCast_eq_intCast_iff' _ _ _).mp e'
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega
  have x := scalar hp.1 hq.1 (congrArg Prod.fst eq)
  have y := scalar hp.2 hq.2 (congrArg Prod.snd eq)
  cases p
  cases q
  simp_all

theorem match_iff {L : ℕ} (big : 54 ≤ L) {p q a b : Pos}
    (hp : box 12 p) (hq : box 12 q) (ha : box 14 a) (hb : box 14 b) :
    reduce L (p.minus a) = reduce L (q.minus b) ↔ p.minus a = q.minus b :=
  ⟨unalias (by omega : 2*26 < L) (spectator hp ha) (spectator hq hb),congrArg _⟩

end Window

variable {s : Sheet} {n : ℕ} {Δ : ℝ}

structure PeriodicRealization (s : Sheet) (n : ℕ) (Δ : ℝ) where
  p : State (Plateau.Spins (Sq (side n)))
  scale : ℝ
  pos : 0 < scale
  sector : Sector (volume n / 9 + 1) p
  norm : mass p = scale * s.D
  form : 2 * cost (ex (side n)) (ey (side n)) Δ (1 + 2*Δ) p =
    scale * ((s.H:ℝ) + Δ * s.P)

theorem PeriodicRealization.attains (r : PeriodicRealization s n Δ) (hd : 0 < s.D) :
    price s Δ ∈ periodic n 1 Δ := by
  have positive : 0 < mass r.p := by rw [r.norm]; have := r.pos; positivity
  have nz : r.p ≠ 0 := fun eq => positive.ne' ((mass_zero r.p).mpr eq)
  have all : On Finset.univ r.p := fun _ _ => Finset.subset_univ _
  have h := normalize (ex (side n)) (ey (side n)) Δ all r.sector nz
  have eq : cost (ex (side n)) (ey (side n)) Δ (1+2*Δ) r.p / mass r.p = price s Δ := by
    unfold price
    rw [r.norm]
    have := r.pos
    field_simp
    linarith [r.form]
  rw [eq] at h
  exact ⟨_,h⟩

theorem periodic_price (hd : 0 < s.D) (h : -(1/2) ≤ Δ) (r : PeriodicRealization s n Δ) :
    finiteWidth n Δ ≤ E n 1 Δ ∧ E n 1 Δ ≤ price s Δ :=
  ⟨finite_le_E h ⟨_,r.attains hd⟩, csInf_le ⟨0,fun _ hy => periodic_nonneg h hy⟩ (r.attains hd)⟩

theorem periodic_small (r : PeriodicRealization small n 1) :
    finiteWidth n 1 ≤ E n 1 1 ∧ E n 1 1 ≤ 444281162/2700549781 := by
  rw [← small_price_real]
  exact periodic_price small_positive (by norm_num) r

theorem periodic_large (r : PeriodicRealization large n 1) :
    finiteWidth n 1 ≤ E n 1 1 ∧ E n 1 1 ≤ 36264323207558/284487583090485 := by
  rw [← large_price_real]
  exact periodic_price large_positive (by norm_num) r

end Kagome.Endpoint

