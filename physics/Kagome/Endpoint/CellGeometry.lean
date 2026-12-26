import Kagome.Endpoint.Opening

/-!
# Arrays of finite guarded cells

A common plane cell occupies a half-open box of side ℓ in its centres.
The sites themselves may cross the box boundary. Separation only uses
the colour and disjointness of the guard centres.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.CellGeometry

open Spin Finset Variational
open Plateau (Spins Cells Color3)
open Projection.Periodic hiding offset
open Opening (Box ink)
open Kagome.Fixed.Projection (Colour)
open Kagome.Fixed.Projection.Torus (Vertex Edge Direction offset offset_lt band grid colour endpoint)
open LocalSpin (vertex site decode)
open scoped Classical

variable {M ℓ m t : ℕ} {u : Plane} {C : Finset Plane} {S : Finset (Spins Plane)}
  {x : Sq M} {c : Color3}

theorem cover_image (x : Sq M) (cover : Covers eastStep northStep C S) :
    Covers (ex M) (ey M) (C.image (point x)) (S.image (siteMap x)) := by
  intro i mi f hi
  obtain ⟨j,mj,rfl⟩ := mem_image.mp mi
  have h : ∃ g : Cells Plane, (torus eastStep northStep).onFace g j ∧ faceMap x g = f := by
    rcases (incidents _ _ _ _).mp hi with rfl|rfl
    · exact ⟨_,(incidents _ _ _ _).mpr (.inl rfl),(map_incident x j).1⟩
    · exact ⟨_,(incidents _ _ _ _).mpr (.inr rfl),(map_incident x j).2⟩
  obtain ⟨g,hj,rfl⟩ := h
  obtain ⟨z,hz,h⟩ := cover j mj g hj
  refine ⟨_,mem_image_of_mem _ hz,?_⟩
  rcases h with rfl|rfl|rfl
  · left; simp [point,faceMap,reduce_e,add_assoc]
  · right; left; simp [point,faceMap,reduce_n,add_assoc]
  · right; right
    cases h : g.2 <;> simp [point,faceMap,h,reduce_e,reduce_n,add_assoc]

theorem box_inj (x : Sq M) (hℓ : ℓ ≤ M)
    (hc : ∀ z ∈ C, Box ℓ u z ∧ ink z = 0) : Set.InjOn (point x) C := by
  have hb : ∀ z ∈ C, Box M u z := by
    intro z hz
    have h := (hc z hz).1
    unfold Box at h ⊢
    omega
  exact fun _ hp _ hq => Opening.box_inj (hb _ hp) (hb _ hq)

def slots (t : ℕ) := (range t) ×ˢ (range t)

theorem slot_mem {i : ℕ × ℕ} : i ∈ slots t ↔ i.1 < t ∧ i.2 < t := by
  simp [slots]

theorem slot_count (t : ℕ) : (slots t).card = t*t := by simp [slots]

def anchor (ℓ : ℕ) (x : Sq M) (i : ℕ × ℕ) : Sq M :=
  x + (((i.1 * ℓ : ℕ) : ZMod M), ((i.2 * ℓ : ℕ) : ZMod M))

def asPoint (i : ℕ × ℕ) (h : i ∈ slots t) : Fixed.Packing.Point t :=
  (⟨i.1,(slot_mem.mp h).1⟩, ⟨i.2,(slot_mem.mp h).2⟩)

theorem anchor_hue (d : 3 ∣ M) (dℓ : 3 ∣ ℓ) (x : Sq M) (i : ℕ × ℕ) (hi : i ∈ slots t) :
    hue d (anchor ℓ x i) = hue d x := by
  change hue d (x + Density.base M ℓ (asPoint i hi)) = _
  rw [map_add,Density.base_colour d dℓ,add_zero]

theorem in_box (x : Sq M) (i : ℕ × ℕ) (hi : i ∈ slots t) {z : Plane} (hz : Box ℓ u z) :
    point (anchor ℓ x i) z - point x u ∈ Density.box ℓ (Density.base M ℓ (asPoint i hi)) := by
  let r := z - u
  have hr : 0 ≤ r.1 ∧ r.1 < ℓ ∧ 0 ≤ r.2 ∧ r.2 < ℓ := by
    simp only [r, Prod.fst_sub, Prod.snd_sub]
    unfold Box at hz
    omega
  let i₁ : Fin ℓ := ⟨r.1.toNat, by omega⟩
  let i₂ : Fin ℓ := ⟨r.2.toNat, by omega⟩
  refine mem_image.mpr ⟨(i₁,i₂),mem_univ _,?_⟩
  have h : ((i₁.val : ZMod M),(i₂.val : ZMod M)) = reducePoint M r := by
    change ((r.1.toNat : ZMod M),(r.2.toNat : ZMod M)) = ((r.1 : ZMod M),(r.2 : ZMod M))
    rw [← Int.cast_natCast (R := ZMod M) r.1.toNat, ← Int.cast_natCast (R := ZMod M) r.2.toNat,
      Int.toNat_of_nonneg hr.1, Int.toNat_of_nonneg hr.2.2.1]
  change Density.base M ℓ (asPoint i hi) + ((i₁.val : ZMod M),(i₂.val : ZMod M)) =
    point (x + Density.base M ℓ (asPoint i hi)) z - point x u
  rw [h,point,point,show r = z-u from rfl,map_sub]
  abel

theorem guarded (d : 3 ∣ M) (dℓ : 3 ∣ ℓ) (fit : t * ℓ ≤ M)
    (hx : hue d x = c) (hc : ∀ z ∈ C, Box ℓ u z ∧ ink z = 0)
    (cover : Covers eastStep northStep C S) :
    Stitch.Guarded (ex M) (ey M) (hue d) c (slots t)
      (fun i => C.image (point (anchor ℓ x i)))
      (fun i => S.image (siteMap (anchor ℓ x i))) := by
  refine ⟨?_,?_,fun _ _ => cover_image _ cover⟩
  · intro i hi p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    rw [Opening.point_ink d, (hc _ hz).2, add_zero,anchor_hue d dℓ x i hi,hx]
  · intro i hi j hj ne
    have e : asPoint i hi ≠ asPoint j hj := fun h =>
      ne (Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h))
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨q,hq,eq⟩ := mem_image.mp hw'
    have hq' := in_box x j hj (hc q hq).1
    rw [eq] at hq'
    exact disjoint_left.mp (Density.disjoint_boxes fit e) (in_box x i hi (hc p hp).1) hq'

/-! ## One period-sized chart with all interior bonds -/

theorem spin_card [NeZero ℓ] (d : 3 ∣ ℓ) :
    Fintype.card (Spins (Sq ℓ)) = 9 * Fixed.Packing.rings ℓ := by
  simp only [Spins,Sq,Fintype.card_sum,Fintype.card_prod,ZMod.card]
  have h := Fixed.Packing.rings_exact d
  omega

theorem chart_centres (u : Plane) (hℓ : 0 < ℓ) (d : 3 ∣ ℓ) :
    ∃ C : Finset Plane, (∀ z, z ∈ C ↔ Box ℓ u z ∧ ink z = 0) ∧
      C.card = Fixed.Packing.rings ℓ := by
  letI : NeZero ℓ := ⟨hℓ.ne'⟩
  let b := (vertex ℓ).symm (point (0 : Sq ℓ) u)
  have base : point (0 : Sq ℓ) u = vertex ℓ b := ((vertex ℓ).apply_symm_apply _).symm
  refine ⟨Opening.centres d b u 0,fun _ => Opening.centres_iff d base,?_⟩
  rw [Opening.centres_count d base,spin_card d]
  omega

def atOffset (u : Plane) (r : Vertex ℓ) : Plane := u + ((r.1.val : ℤ),(r.2.val : ℤ))

def tile (ℓ : ℕ) (u : Plane) (C : Finset Plane) : Finset (Spins Plane) :=
  Variational.rings eastStep northStep C ∪
    ((univ.image fun j : Edge ℓ => Opening.leaving (atOffset u j.1) j.2).filter
        (Guards eastStep northStep C))

theorem tile_cover (ℓ : ℕ) (u : Plane) (C : Finset Plane) :
    Covers eastStep northStep C (tile ℓ u C) := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact rings_covers _ _ _ i h
  · exact (mem_filter.mp h).2

/-- Inject into the spin set of the torus of the cell's own side.
Injectivity on centres implies injectivity on all occupied sites. -/
theorem sites_card (hℓ : 0 < ℓ) (d : 3 ∣ ℓ) (hc : ∀ z ∈ C, Box ℓ u z ∧ ink z = 0)
    (cover : Covers eastStep northStep C S) : S.card ≤ 9 * Fixed.Packing.rings ℓ := by
  letI : NeZero ℓ := ⟨hℓ.ne'⟩
  have hi := Opening.sites_inj (Opening.face_inj_of_centres d (fun z hz => (hc z hz).2)
    cover (box_inj (0 : Sq ℓ) le_rfl hc))
  rw [← card_image_iff.mpr hi, ← spin_card d]
  exact card_le_univ _

theorem off_grid {p : ℕ} (hℓ : 0 < ℓ) (h : ¬ band ℓ p) : 4 < p % ℓ ∧ p % ℓ + 4 < ℓ := by
  have h₁ : ¬ (p ≤ p/ℓ * ℓ + 4 ∧ p/ℓ * ℓ ≤ p + 4) := fun k => h ⟨p/ℓ,k⟩
  have h₂ : ¬ (p ≤ (p/ℓ+1) * ℓ + 4 ∧ (p/ℓ+1) * ℓ ≤ p + 4) := fun k => h ⟨p/ℓ+1,k⟩
  rw [Nat.add_mul, Nat.one_mul] at h₂
  have lt := Nat.mod_lt p hℓ
  have eq := Nat.div_add_mod p ℓ
  rw [Nat.mul_comm ℓ] at eq
  omega

/-! ## Location of a vertex in its cell -/

variable {b y : Vertex M}

def indexOf (ℓ : ℕ) (b y : Vertex M) : ℕ × ℕ :=
  (offset b.1 y.1 / ℓ,offset b.2 y.2 / ℓ)

def localOf (hℓ : 0 < ℓ) (b y : Vertex M) : Vertex ℓ :=
  (⟨offset b.1 y.1 % ℓ, Nat.mod_lt _ hℓ⟩,⟨offset b.2 y.2 % ℓ, Nat.mod_lt _ hℓ⟩)

theorem index_mem (hℓ : 0 < ℓ) (fit : M = t * ℓ) (b y : Vertex M) :
    indexOf ℓ b y ∈ slots t := by
  rw [slot_mem, indexOf]
  exact ⟨(Nat.div_lt_iff_lt_mul hℓ).mpr ((offset_lt _ _).trans_eq fit),
    (Nat.div_lt_iff_lt_mul hℓ).mpr ((offset_lt _ _).trans_eq fit)⟩

theorem inside (hℓ : 0 < ℓ) (u : Plane) (b y : Vertex M) :
    Box ℓ u (atOffset u (localOf hℓ b y)) := by
  have hx := Nat.mod_lt (offset b.1 y.1) hℓ
  have hy := Nat.mod_lt (offset b.2 y.2) hℓ
  simp only [Box,atOffset,localOf,Prod.fst_add,Prod.snd_add]
  omega

theorem interior (hℓ : 0 < ℓ) (hc : ∀ z, z ∈ C ↔ Box ℓ u z ∧ ink z = 0)
    {j : Edge M} (hg : ¬ grid ℓ b j.1) :
    Opening.leaving (atOffset u (localOf hℓ b j.1)) j.2 ∈ tile ℓ u C := by
  refine mem_union_right _ (mem_filter.mpr ⟨mem_image.mpr
    ⟨(localOf hℓ b j.1,j.2),mem_univ _,rfl⟩,?_⟩)
  intro f hi
  obtain ⟨p,hp,hz⟩ := Opening.zero_corner f
  have hx := off_grid (ℓ:=ℓ) (p:=offset b.1 j.1.1) hℓ (fun h => hg (.inl h))
  have hy := off_grid (ℓ:=ℓ) (p:=offset b.2 j.1.2) hℓ (fun h => hg (.inr h))
  refine ⟨p,(hc p).mpr ⟨Opening.corner_inside ?_ ?_ hi hp,hz⟩,hp⟩
  all_goals simp only [atOffset,localOf,Prod.fst_add,Prod.snd_add]; omega

variable [NeZero M]

theorem point_atOffset (hℓ : 0 < ℓ) (base : point x u = vertex M b) (y : Vertex M) :
    point (anchor ℓ x (indexOf ℓ b y)) (atOffset u (localOf hℓ b y)) = vertex M y := by
  let a : Sq M := (((offset b.1 y.1 / ℓ * ℓ : ℕ) : ZMod M),
    ((offset b.2 y.2 / ℓ * ℓ : ℕ) : ZMod M))
  let p : Plane := (((offset b.1 y.1 % ℓ : ℕ) : ℤ),((offset b.2 y.2 % ℓ : ℕ) : ℤ))
  change point (x+a) (u+p) = vertex M y
  rw [point,map_add,add_add_add_comm,show x + reducePoint M u = vertex M b from base]
  have cst (r s : Fin M) :
      (r.val : ZMod M) + (((offset r s / ℓ * ℓ : ℕ) : ZMod M) +
        ((offset r s % ℓ : ℕ) : ZMod M)) = s.val := by
    rw [← Nat.cast_add,Nat.mul_comm _ ℓ,Nat.div_add_mod,Opening.cast_offset]
  apply Prod.ext <;> simp only [LocalSpin.vertex_apply,Prod.fst_add,Prod.snd_add,
    a,p,reducePoint,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_natCast] <;> apply cst

theorem leaving_at {j : Edge M} {z : Plane} (h : point x z = vertex M j.1) :
    siteMap x (Opening.leaving z j.2) = site M j := by
  unfold point at h
  rcases j with ⟨y,v⟩
  cases v <;> simp [Opening.leaving,siteMap,east,north,Variational.diag,site,point,
    reduce_e,reduce_n,← add_sub_assoc] at h ⊢ <;> simp [h]

theorem arriving_at {j : Edge M} {z : Plane} (h : point x z = vertex M (endpoint j)) :
    siteMap x (Opening.arriving z j.2) = site M j := by
  unfold point at h
  rcases j with ⟨y,v⟩
  cases v <;> simp [Opening.arriving,siteMap,east,north,Variational.diag,site,point,
    reduce_e,reduce_n,← add_sub_assoc,endpoint,LocalSpin.vertex_east,LocalSpin.vertex_north,
    LocalSpin.vertex_south,LocalSpin.vertex_west] at h ⊢ <;> simp [h]

theorem centre_local (d : 3 ∣ M) (hℓ : 0 < ℓ) (dℓ : 3 ∣ ℓ)
    (fit : M = t * ℓ) (base : point x u = vertex M b)
    {a : Colour} (ha : hue d x = (a.val : ZMod 3))
    (hc : ∀ z, z ∈ C ↔ Box ℓ u z ∧ ink z = 0) (hy : colour y = a) :
    atOffset u (localOf hℓ b y) ∈ C := by
  refine (hc _).mpr ⟨inside hℓ u b y,?_⟩
  have h := Opening.point_ink d (anchor ℓ x (indexOf ℓ b y)) (atOffset u (localOf hℓ b y))
  rw [point_atOffset hℓ base,Opening.colour_eq d,hy,anchor_hue d dℓ x _ (index_mem hℓ fit b y),ha] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem supported (d : 3 ∣ M) (hℓ : 0 < ℓ) (dℓ : 3 ∣ ℓ)
    (fit : M = t * ℓ) (base : point x u = vertex M b)
    {a : Colour} (ha : hue d x = (a.val : ZMod 3))
    (hc : ∀ z, z ∈ C ↔ Box ℓ u z ∧ ink z = 0)
    {ξ : Localization.Wave M} (h : Convergence.Ready ℓ m b a ξ) :
    On ((slots t).biUnion (fun i => (tile ℓ u C).image (siteMap (anchor ℓ x i)))) (decode ξ) := by
  intro w hw i hi
  obtain ⟨j,rfl⟩ := (site M).surjective i
  by_cases hs : colour j.1 = a
  · refine mem_biUnion.mpr ⟨_,index_mem hℓ fit b j.1,mem_image.mpr
      ⟨_,mem_union_left _ ?_,leaving_at (point_atOffset hℓ base j.1)⟩⟩
    exact mem_biUnion.mpr ⟨_,centre_local d hℓ dℓ fit base ha hc hs,Opening.leaving_mem _ _⟩
  by_cases he : colour (endpoint j) = a
  · refine mem_biUnion.mpr ⟨_,index_mem hℓ fit b (endpoint j),mem_image.mpr
      ⟨_,mem_union_left _ ?_,arriving_at (point_atOffset hℓ base (endpoint j))⟩⟩
    exact mem_biUnion.mpr ⟨_,centre_local d hℓ dℓ fit base ha hc he,Opening.arriving_mem _ _⟩
  have hg : ¬ grid ℓ b j.1 := by
    intro bad
    let s := (LocalSpin.sample M).symm w
    have hj : s j = true := (LocalSpin.site_mem s j).mp (by simp [s,hi])
    have empty := h.empty_bridge (j:=j) (s:=s) hw bad (.inl rfl) hs he
    simp [hj] at empty
  exact mem_biUnion.mpr ⟨_,index_mem hℓ fit b j.1,
    mem_image.mpr ⟨_,interior hℓ hc hg,leaving_at (point_atOffset hℓ base j.1)⟩⟩

/-- Partition the auxiliary state into identical *domains*, with no
restriction on its entanglement. The occupation decomposition is separate. -/
theorem partition (d : 3 ∣ M) (hℓ : 0 < ℓ) (dℓ : 3 ∣ ℓ) (dvd : ℓ ∣ M)
    {a : Colour} {ξ : Localization.Wave M} (h : Convergence.Ready ℓ m b a ξ) :
    ∃ (I : Finset (ℕ × ℕ)) (x : ℕ × ℕ → Sq M) (u : Plane)
      (C : Finset Plane) (S : Finset (Spins Plane)),
      (∀ z ∈ C, Box ℓ u z ∧ ink z = 0) ∧ Covers eastStep northStep C S ∧
      C.card = Fixed.Packing.rings ℓ ∧ S.card ≤ 9 * Fixed.Packing.rings ℓ ∧
      I.card * Fixed.Packing.rings ℓ = Fixed.Packing.rings M ∧
      Stitch.Guarded (ex M) (ey M) (hue d) (a.val : ZMod 3) I
        (fun i => C.image (point (x i))) (fun i => S.image (siteMap (x i))) ∧
      On (I.biUnion (fun i => S.image (siteMap (x i)))) (decode ξ) := by
  obtain ⟨t,ht⟩ := dvd
  have fit : M = t * ℓ := ht.trans (Nat.mul_comm _ _)
  obtain ⟨x,u,base,ha⟩ := Opening.align d b a
  obtain ⟨C,hc,count⟩ := chart_centres u hℓ dℓ
  have insideC (z : Plane) (hz : z ∈ C) := (hc z).mp hz
  have cover := tile_cover ℓ u C
  refine ⟨slots t, anchor ℓ x, u, C, tile ℓ u C, insideC, cover, count,
    sites_card hℓ dℓ insideC cover,?_,guarded d dℓ fit.ge ha insideC cover,
    supported d hℓ dℓ fit base ha hc h⟩
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3)
  rw [slot_count,Nat.mul_assoc,Fixed.Packing.rings_exact dℓ,
    Fixed.Packing.rings_exact d,fit,Nat.mul_mul_mul_comm]

end Kagome.Endpoint.CellGeometry
