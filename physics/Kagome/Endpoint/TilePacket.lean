import Kagome.Endpoint.TileWave
import Kagome.Endpoint.TileSumDefs
import Kagome.Endpoint.TileLabelsNorm
/-!
A physical packet is a sum of translated tensor products. Its support
uses exactly the touched rings, occupied bridges and both ends of each
bridge. We can choose this finite domain for every positive packet side.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
noncomputable section
namespace Kagome.Endpoint.Tile
open Spin Finset Variational Certificate
open Plateau (Spins)
open RingGeometry
open scoped Classical ComplexConjugate

open Certificate.Packet

def ringsOf (w : List Token) : Finset Pos :=
  w.toFinset.image Token.pos ∪ (bridges w).image (fun b => b.1.plus (step b.2))

def words (rs : List Row) (k : ℕ) : Finset (List Token) :=
  ((anchors k).flatMap fun a => rs.map (fun u => word u a)).toFinset

def domain (rs : List Row) (k : ℕ) := (words rs k).biUnion ringsOf
def edges (rs : List Row) (k : ℕ) := (words rs k).biUnion bridges

def modes (w : List Token) (z : Pos) : Mode := basisMode (label w z)

def vector (C : Finset Pos) (w : List Token) := wave C (bridges w) (modes w)

def packet (C : Finset Pos) (rs : List Row) (k : ℕ) : PatchState :=
  ((anchors k).map fun a => (rs.map fun u => u.coeff • vector C (word u a)).sum).sum

variable {C : Finset Pos} {B : Finset BondKey} {rs : List Row} {k : ℕ} {s : Sheet}
  {w : List Token} {a b : Pos} {u : Row}

theorem in_words (ha : a ∈ anchors k) (hu : u ∈ rs) : word u a ∈ words rs k :=
  List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨u,hu,rfl⟩⟩)

theorem bridge_subset_edges (h : w ∈ words rs k) : bridges w ⊆ edges rs k :=
  fun _ hb => mem_biUnion.mpr ⟨w,h,hb⟩

theorem domain_internal (rs : List Row) (k : ℕ) : Internal (domain rs k) (edges rs k) := by
  intro b hb
  obtain ⟨w,hw,hb⟩ := mem_biUnion.mp hb
  have left : b.1 ∈ w.toFinset.image Token.pos :=
    mem_image.mpr ⟨_,List.mem_toFinset.mpr (mem_bridges.mp hb),rfl⟩
  exact ⟨mem_biUnion.mpr ⟨w,hw,mem_union_left _ left⟩,
    mem_biUnion.mpr ⟨w,hw,mem_union_right _ (mem_image_of_mem _ hb)⟩⟩

theorem domain_fits (rs : List Row) (ha : a ∈ anchors k) : Fits (domain rs k) rs a := by
  intro u hu
  have hw := in_words ha hu
  exact ⟨fun t ht => mem_biUnion.mpr ⟨_,hw,mem_union_left _
    (mem_image_of_mem _ (List.mem_toFinset.mpr ht))⟩,
    fun b hb => (domain_internal rs k b (bridge_subset_edges hw hb)).2⟩

theorem canonical (h : Closed s) :
    ∀ u ∈ Replay.decoded s.tree, Replay.Canonical Local.sparseTables.weights u := by
  obtain ⟨_,r⟩ := h.table
  exact r.valid

theorem packet_zero (t : Conf) (h : ∀ w ∈ words rs k, vector C w t = 0) :
    packet C rs k t = 0 := by
  have sum_zero {α : Type} (xs : List α) (f : α → PatchState)
      (hz : ∀ x ∈ xs, f x t = 0) : (xs.map f).sum t = 0 := by
    induction xs with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,Pi.add_apply,hz a List.mem_cons_self,zero_add]
      exact ih fun i hi => hz i (List.mem_cons_of_mem _ hi)
  apply sum_zero
  intro a ha
  apply sum_zero
  intro u hu
  rw [Pi.smul_apply,h _ (in_words ha hu),smul_zero]

theorem packet_on (rs : List Row) (k : ℕ) :
    On (support C (edges rs k)) (packet C rs k) := by
  intro t h
  by_contra out
  exact h (packet_zero t fun w hw => by
    by_contra nz
    exact out (wave_on C (bridge_subset_edges hw) (modes w) t nz))

theorem packet_sector (can : ∀ u ∈ rs, Replay.Canonical Local.sparseTables.weights u) (k : ℕ) :
    Sector ((centres (domain rs k)).card+1) (packet (domain rs k) rs k) := by
  rw [card_centres]
  intro t ht
  apply packet_zero
  intro w hw
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  have sec := wave_sector (domain rs k) (bridges (word u a)) (label (word u a))
  rw [occupation (can u hu) ((domain_fits rs ha) u hu).1] at sec
  exact sec t ht

end Kagome.Endpoint.Tile
