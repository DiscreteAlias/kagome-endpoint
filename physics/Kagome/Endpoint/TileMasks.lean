import Kagome.Endpoint.TileLocal
import Kagome.Endpoint.RingGeometryFaces

/-! The exact correspondence between bit masks and physical spin occupations. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
noncomputable section
namespace Kagome.Endpoint.Tile
open Spin Finset Variational Certificate
open Plateau (Spins)
open RingGeometry
open scoped Classical ComplexConjugate

abbrev Conf := Finset (Spins Plane)
abbrev BondKey := Pos × Fin 3
abbrev Pattern (C : Finset Pos) := C → Fin 64
def pin (b : BondKey) := bridge b.1 b.2
theorem pin_inj : Function.Injective pin :=
  fun _ _ h => Prod.ext (bridge_inj.mp h).1 (bridge_inj.mp h).2

def bits (a b c d e f : Bool) : Fin 64 :=
  ⟨(a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat) % 64, by omega⟩

theorem bits_read : ∀ (a b c d e f : Bool) (s : Fin 6),
    Local.occupied (bits a b c d e f) s =
      (if s = 0 then a else if s = 1 then b else if s = 2 then c else
       if s = 3 then d else if s = 4 then e else f) := by decide +kernel

theorem bits_ext (m n : Fin 64) (h : ∀ i : Fin 6, Local.occupied m i = Local.occupied n i) :
    m = n := by
  have re : ∀ k : Fin 64, bits (Local.occupied k 0) (Local.occupied k 1) (Local.occupied k 2)
    (Local.occupied k 3) (Local.occupied k 4) (Local.occupied k 5) = k := by decide +kernel
  have e := re m
  rw [show Local.occupied m 0 = _ from h 0,show Local.occupied m 1 = _ from h 1,
      show Local.occupied m 2 = _ from h 2,show Local.occupied m 3 = _ from h 3,
      show Local.occupied m 4 = _ from h 4,show Local.occupied m 5 = _ from h 5] at e
  exact e.symm.trans (re n)

def read (t : Conf) (z : Pos) : Fin 64 := bits
  (decide (ring z 0 ∈ t)) (decide (ring z 1 ∈ t)) (decide (ring z 2 ∈ t))
  (decide (ring z 3 ∈ t)) (decide (ring z 4 ∈ t)) (decide (ring z 5 ∈ t))

theorem read_at (t : Conf) (z : Pos) (s : Fin 6) :
    Local.occupied (read t z) s = true ↔ ring z s ∈ t := by
  rw [read,bits_read]
  rcases six s with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

def maskSites (z : Pos) (m : Fin 64) := (univ.filter (fun i : Fin 6 =>
  Local.occupied m i = true)).image (ring z)
def config (C : Finset Pos) (A : Finset BondKey) (x : Pattern C) : Conf :=
  C.attach.biUnion (fun z => maskSites z (x z)) ∪ A.image pin

variable {C : Finset Pos} {A B : Finset BondKey} {z : Pos} {t : Conf}
theorem config_ring (x : Pattern C) (h : z ∈ C) (i : Fin 6) :
    ring z i ∈ config C A x ↔ Local.occupied (x ⟨z,h⟩) i = true := by
  constructor
  · intro hi
    rcases mem_union.mp hi with raw|br
    · obtain ⟨⟨y,hy⟩,_,ht⟩ := mem_biUnion.mp raw
      obtain ⟨s,hs,he⟩ := mem_image.mp ht
      obtain ⟨rfl,rfl⟩ := ring_inj.mp he
      exact (mem_filter.mp hs).2
    · obtain ⟨b,_,he⟩ := mem_image.mp br
      exact (ring_ne_bridge _ _ _ _ he.symm).elim
  · intro hi
    exact mem_union_left _ (mem_biUnion.mpr ⟨⟨z,h⟩,mem_attach _ _,
      mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩)

theorem config_pin (x : Pattern C) (b : BondKey) : pin b ∈ config C A x ↔ b ∈ A := by
  constructor
  · intro h
    rcases mem_union.mp h with raw|br
    · obtain ⟨z,_,hz⟩ := mem_biUnion.mp raw
      obtain ⟨i,_,e⟩ := mem_image.mp hz
      exact (ring_ne_bridge _ _ _ _ e).elim
    · obtain ⟨b',hb',he⟩ := mem_image.mp br
      exact pin_inj he ▸ hb'
  · intro h
    exact mem_union_right _ (mem_image_of_mem _ h)

theorem config_read (x : Pattern C) (z : C) : read (config C A x) z = x z := by
  apply bits_ext
  intro i
  exact Bool.eq_iff_iff.mpr ((read_at _ _ _).trans (config_ring x z.property i))

theorem config_inj (C : Finset Pos) (A : Finset BondKey) :
    Function.Injective (config C A) := by
  intro x y he
  funext z
  exact (config_read (A:=A) x z).symm.trans ((congrArg (fun t => read t z) he).trans
    (config_read y z))

theorem in_config (x : Pattern C) (h : A ⊆ B) : config C A x ⊆ support C B := by
  intro i hi
  rcases mem_union.mp hi with raw|br
  · obtain ⟨z,_,hz⟩ := mem_biUnion.mp raw
    obtain ⟨s,_,rfl⟩ := mem_image.mp hz
    exact (mem_ring _).mpr z.property
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp br
    exact mem_bridge.mpr (h hb)

def Valid (C : Finset Pos) (A : Finset BondKey) (t : Conf) :=
  t ⊆ support C A ∧ ∀ b ∈ A, pin b ∈ t

theorem valid_config (x : Pattern C) : Valid C A (config C A x) :=
  ⟨in_config x (Subset.refl _),fun b hb => (config_pin x b).mpr hb⟩

theorem Valid.pin_mem (h : Valid C A t) (b : BondKey) : pin b ∈ t ↔ b ∈ A :=
  ⟨fun hb => mem_bridge.mp (h.1 hb),h.2 b⟩

theorem Valid.recover (h : Valid C A t) :
    config C A (fun z => read t z) = t := by
  have sub := in_config (C:=C) (fun z => read t z) (Subset.refl A)
  ext i
  by_cases hi : i ∈ support C A
  · rcases mem_union.mp hi with a|a
    · obtain ⟨⟨z,s⟩,hz,rfl⟩ := mem_image.mp a
      exact (config_ring _ (mem_product.mp hz).1 s).trans (read_at _ _ _)
    · obtain ⟨b,_,rfl⟩ := mem_image.mp a
      exact (config_pin _ b).trans (h.pin_mem b).symm
  · exact iff_of_false (fun hh => hi (sub hh)) (fun hh => hi (h.1 hh))

theorem mask_card (z : Pos) (m : Fin 64) : (maskSites z m).card = pop6 m := by
  have inj : Function.Injective (ring z) := fun _ _ h => (ring_inj.mp h).2
  rw [maskSites,card_image_of_injective _ inj]
  revert m
  decide +kernel

theorem config_card (x : Pattern C) (A : Finset BondKey) :
    (config C A x).card = (∑ z : C, pop6 (x z)) + A.card := by
  have sep : ∀ i j : C, i ≠ j → Disjoint (maskSites i (x i)) (maskSites j (x j)) := by
    intro i j ne
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨_,_,rfl⟩ := mem_image.mp hp
    obtain ⟨_,_,he⟩ := mem_image.mp hq
    exact ne (Subtype.ext (ring_inj.mp he).1.symm)
  have d : Disjoint (C.attach.biUnion (fun z => maskSites z (x z))) (A.image pin) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨_,_,hz⟩ := mem_biUnion.mp hi
    obtain ⟨_,_,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,he⟩ := mem_image.mp hj
    exact ring_ne_bridge _ _ _ _ he.symm
  rw [config,card_union_of_disjoint d,card_image_of_injective _ pin_inj,
    card_biUnion (fun i _ j _ => sep i j)]
  simp only [mask_card,attach_eq_univ]

end Kagome.Endpoint.Tile
