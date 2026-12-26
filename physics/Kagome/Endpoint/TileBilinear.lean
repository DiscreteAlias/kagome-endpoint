import Kagome.Endpoint.TileAction
import Kagome.Endpoint.RingGeometryCost

/-! Polarized energy of a physical triangle. The kinetic form includes
the three occupation diagonals and both directions of every hop. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
noncomputable section
namespace Kagome.Endpoint.Tile
open Spin Finset Variational Certificate
open Plateau (Spins)
open RingGeometry
open scoped Classical ComplexConjugate

def pairK (S : Conf) (p q : PatchState) (i j k : Spins Plane) : ℂ :=
  localBra S (number i p) (number i q) +
  localBra S (number j p) (number j q) +
  localBra S (number k p) (number k q) +
  (localBra S (raise j p) (raise i q) + localBra S (raise i p) (raise j q)) +
  (localBra S (raise k p) (raise j q) + localBra S (raise j p) (raise k q)) +
  (localBra S (raise i p) (raise k q) + localBra S (raise k p) (raise i q))

def pairD (S : Conf) (p q : PatchState) (i j k : Spins Plane) : ℂ :=
  2 * (localBra S (number i p) (number j q) +
       localBra S (number j p) (number k q) +
       localBra S (number k p) (number i q))

theorem localCost_pairs (S : Conf) (p : PatchState) (Δ : ℝ) (i j k : Spins Plane) :
    localCost S p Δ i j k = (pairK S p p i j k).re + Δ * (pairD S p p i j k).re := by
  have half (x : ℂ) : ((1/2:ℂ) * x).re = (1/2:ℝ) * x.re := by
    simp
  have twice (x : ℂ) : ((2:ℂ) * x).re = 2 * x.re := by
    simp
  simp only [localCost,RingGeometry.occ,pairK,pairD,localBond,Complex.add_re,Complex.re_ofReal_mul,
    half,twice]
  ring

def spectators (C : Finset Pos) (z : Pos) (F G : Pos → Mode) : ℤ :=
  ∏ y ∈ C.erase z, dot (F y) (G y)

theorem spectators_left (C : Finset Pos) (z : Pos) (F G : Pos → Mode) (f : Mode) :
    spectators C z (changeAt z f F) G = spectators C z F G := by
  apply prod_congr rfl
  intro y hy
  simp [changeAt,(mem_erase.mp hy).1]

theorem spectators_right (C : Finset Pos) (z : Pos) (F G : Pos → Mode) (g : Mode) :
    spectators C z F (changeAt z g G) = spectators C z F G := by
  apply prod_congr rfl
  intro y hy
  simp [changeAt,(mem_erase.mp hy).1]

theorem change_self (z : Pos) (f : Mode) (F : Pos → Mode) : changeAt z f F z = f := by
  simp [changeAt]

variable {C : Finset Pos} {A D B : Finset BondKey} {z : Pos}

theorem bra_split (hz : z ∈ C) (ha : A ⊆ B) (hd : D ⊆ B) (F G : Pos → Mode) :
    localBra (support C B) (wave C A F) (wave C D G) =
      ((if A = D then spectators C z F G * dot (F z) (G z) else 0 : ℤ) : ℂ) := by
  rw [pairing ha hd,spectators,prod_erase_mul _ _ hz]

theorem bra_zero_right (S : Conf) (p : PatchState) : localBra S p 0 = 0 := by
  simp [localBra]

theorem bra_zero_left (S : Conf) (p : PatchState) : localBra S 0 p = 0 := by
  simp [localBra]
end Kagome.Endpoint.Tile

