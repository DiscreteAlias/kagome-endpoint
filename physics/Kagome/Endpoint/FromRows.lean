import Kagome.Certificate.DiagonalResult
import Kagome.Endpoint.Results
import Kagome.Certificate.LocalClosed
import Kagome.Certificate.PacketPairs

/-!
The physical realization problem expressed solely in terms of the packed
amplitudes, spectator products and local three-spin matrix elements.
This module assumes no specific witness has passed either evaluation.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint
open Spin Variational Certificate Certificate.Packet Filter Topology
open Certificate.Packed (Tree dTerm treeSpec)

def rowNorm (t : Tree) : ℕ := (t.rows.map dTerm).sum

def blocks (f : Columns → ℤ) (k : ℕ) (t : Tree) : ℤ :=
  ((anchors k).map fun a =>
    ((anchors k).map fun b => f (Local.blockColumns t (b.minus a))).sum).sum

def rowPrice (t : Tree) (Δ : ℝ) (k : ℕ) : ℝ :=
  ((blocks Columns.h k t : ℝ) / ((k:ℝ) * k) +
    Δ * ((blocks Columns.p k t : ℝ) / ((k:ℝ) * k))) / (2 * rowNorm t)

variable {s : Sheet} {k : ℕ}

theorem blocks_packet (h : ExactColumns s) (f : Columns → ℤ) (hf : f {} = 0) (n : ℕ) :
    blocks f n s.tree = translatedSum f n s.entries := by
  unfold blocks
  simp only [Local.blockColumns_eq]
  exact h.packet f hf n

theorem rowNorm_eq (s : Sheet) : rowNorm s.tree = s.D :=
  (treeSpec s.tree).2.1.symm

theorem rowPrice_eq (h : ExactColumns s) (Δ : ℝ) (n : ℕ) :
    rowPrice s.tree Δ n = packetPrice s Δ n := by
  unfold rowPrice
  rw [rowNorm_eq s,blocks_packet h Columns.h rfl,blocks_packet h Columns.p rfl]
  rfl

/-- This is an outstanding obligation. Its type contains no displacement
table, proposed numerical energy or coincidence with the bulk width. -/
structure RowRealization (t : Tree) (n : ℕ) where
  C : Finset Plane
  S : Finset (Plateau.Spins Plane)
  p : PatchState
  scale : ℝ
  pos : 0 < scale
  mono : ∀ z ∈ C, (z.1 : ZMod 3) - (z.2 : ZMod 3) = 0
  cover : Covers eastStep northStep C S
  supported : On S p
  sector : Sector (C.card + 1) p
  norm : weightD S p = scale * (n:ℝ) * n * rowNorm t
  hopping : 2 * unscaled C S p 0 = scale * blocks Columns.h n t
  density : 2 * (unscaled C S p 1 - unscaled C S p 0) = scale * blocks Columns.p n t

def RowRealization.packet (r : RowRealization s.tree k) (h : ExactColumns s) :
    PacketRealization s k where
  C := r.C
  S := r.S
  p := r.p
  scale := r.scale
  pos := r.pos
  mono := r.mono
  cover := r.cover
  supported := r.supported
  sector := r.sector
  norm := by rw [r.norm,rowNorm_eq s]
  hopping := by rw [r.hopping,blocks_packet h Columns.h rfl]
  density := by rw [r.density,blocks_packet h Columns.p rfl]

theorem upper_from_rows (h : ExactColumns s) (hd : 0 < s.D) {Δ : ℝ} (d : -(1/2) ≤ Δ)
    (states : ∀ᶠ k in atTop, Nonempty (RowRealization s.tree k)) :
    bulkWidth Δ ≤ ε 1 Δ ∧ ε 1 Δ ≤ price s Δ :=
  upper_from_packets d hd (states.mono fun _ r => r.map (fun a => a.packet h))

end Kagome.Endpoint
