import Kagome.Endpoint.TileLabels
import Kagome.Endpoint.RingGeometry

/-! Contractions indexed by a pair of translated physical rows. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Tile
open Finset Certificate
open RingGeometry (key)

def restGram (C : Finset Pos) (w v : List Token) (z : Pos) : ℤ :=
  ∏ y ∈ C.erase z, gram (label w y) (label v y)

def rowPairs (rs : List Row) (a b : Pos) (F : List Token → List Token → ℤ) : ℤ :=
  (rs.map fun u => (rs.map fun v => u.coeff * v.coeff * F (word u a) (word v b)).sum).sum

def totalPair (C : Finset Pos) (f : List Token → List Token → Pos → Fin 6 → ℤ)
    (w v : List Token) : ℤ :=
  ∑ z ∈ C, ∑ i : Fin 6, restGram C w v z * f w v z i

def Fits (C : Finset Pos) (rs : List Row) (a : Pos) : Prop :=
  ∀ u ∈ rs, (∀ t ∈ word u a, t.pos ∈ C) ∧
    ∀ k ∈ bridges (word u a), k.1.plus (step k.2) ∈ C

def ringK (w v : List Token) (z : Pos) (i : Fin 6) : ℤ :=
  if bridges w = bridges v then
    Local.triangle Local.kinetic i (label w z) (label v z) false false
  else 0

def ringP (w v : List Token) (z : Pos) (i : Fin 6) : ℤ :=
  if bridges w = bridges v then
    Local.triangle Local.density i (label w z) (label v z) false false
  else 0

def bridgeD (w v : List Token) (z : Pos) (i : Fin 6) : ℤ :=
  if bridges w = bridges v ∧ key z i ∈ bridges w then
    gram (label w z) (label v z)
  else 0

def radialD (w v : List Token) (z : Pos) (i : Fin 6) : ℤ :=
  if bridges w = bridges v ∧ key z i ∈ bridges w then
    Local.triangle Local.density i (label w z) (label v z) true true -
      Local.triangle Local.density i (label w z) (label v z) false false
  else 0

def radialH (w v : List Token) (z : Pos) (i : Fin 6) : ℤ :=
  (if (bridges w).erase (key z i) = bridges v ∧ key z i ∈ bridges w then
    Local.triangle Local.kinetic i (label w z) (label v z) true false
  else 0) +
  (if bridges w = (bridges v).erase (key z i) ∧ key z i ∈ bridges v then
    Local.triangle Local.kinetic i (label w z) (label v z) false true
  else 0)

end Kagome.Endpoint.Tile
