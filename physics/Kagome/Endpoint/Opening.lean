import Kagome.Endpoint.LocalSpinMap

/-!
# Opening a single periodic cell

A guarded set of plane sites can span a whole period. Different exterior
sites of its triangles may then have the same image on the torus. The key
injectivity is on the guarded *faces*, which follows from the injectivity
of their monochromatic centres. It suffices to preserve every matrix
element on the occupied support.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.Opening

open Spin Finset Variational
open Plateau (Spins Cells Color3 source target first second third form form_add cellsOf)
open Projection.Periodic

variable {m n L : ℕ} {Δ e : ℝ} {C : Finset Plane} {S : Finset (Spins Plane)}

/-! ## A face chart from a centre chart -/

def ink : Plane →+ Color3 where
  toFun x := (x.1 : ZMod 3) - (x.2 : ZMod 3)
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]; abel

theorem ink_e : ink eastStep = 1 := by simp [ink,eastStep]
theorem ink_n : ink northStep = -1 := by simp [ink,northStep]

theorem point_ink (d : 3 ∣ L) (x : Sq L) (z : Plane) :
    hue d (point x z) = hue d x + ink z := by
  rw [point,map_add]
  change _ + (ZMod.castHom d (ZMod 3) (z.1 : ZMod L) -
    ZMod.castHom d (ZMod 3) (z.2 : ZMod L)) = _
  rw [map_intCast,map_intCast]
  rfl

theorem centre_of_face (cover : Covers eastStep northStep C S)
    {f : Cells Plane} (hf : f ∈ faces S) : ∃ p ∈ C, Corner eastStep northStep f p := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hf
  apply cover i hi f
  rw [incidents]
  simpa only [mem_insert,mem_singleton] using h

/-- Each chosen centre is lifted once. The colour of the base and the
orientation then fix which of the six incident faces has been lifted. -/
theorem face_inj_of_centres {x : Sq L} (d : 3 ∣ L)
    (mono : ∀ p ∈ C, ink p = 0) (cover : Covers eastStep northStep C S)
    (inj : Set.InjOn (point x) C) : Set.InjOn (faceMap x) (faces S) := by
  intro f hf g hg eq
  obtain ⟨p,hp,cp⟩ := centre_of_face cover hf
  obtain ⟨q,hq,cq⟩ := centre_of_face cover hg
  have he : point x f.1 = point x g.1 := congrArg Prod.fst eq
  have hb : f.2 = g.2 := congrArg (fun t : Cells (Sq L) => t.2) eq
  let a := g.1 - f.1
  have ha : reducePoint L a = 0 := by
    rw [show a = g.1 - f.1 from rfl,map_sub,sub_eq_zero]
    exact add_left_cancel he.symm
  have hz : ink a = 0 := by
    have h := point_ink d x a
    rw [point,ha,add_zero] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  have ca : Corner eastStep northStep g (p+a) := by
    unfold Corner at cp ⊢
    rw [hb] at cp
    rcases cp with h|h|h
    · left; rw [h]; unfold a; abel
    · right; left; rw [h]; unfold a; abel
    · right; right; rw [h]; unfold a; split <;> abel
  have eqp : p + a = q := corner_unique ink ink_e ink_n ca cq
    (by rw [map_add,mono _ hp,mono _ hq,hz,add_zero])
  have hpq : p = q := inj hp hq (by rw [← eqp,point,point,map_add,ha,add_zero])
  have za : a = 0 := add_left_cancel (eqp.trans (hpq.symm.trans (add_zero _).symm))
  exact Prod.ext (sub_eq_zero.mp za).symm hb

/-- Every site actually present in the chart has a unique preimage on
each touched triangle. This allows multiple copies of an empty bridge. -/
theorem faithful_face {x : Sq L} (inj : Set.InjOn (faceMap x) (faces S))
    {f : Cells Plane} (hf : f ∈ faces S) {i : Spins Plane}
    (hi : (torus eastStep northStep).onFace f i) : Faithful S (siteMap x) i := by
  intro j hj eq
  rcases (incidents _ _ _ _).mp hi with rfl | rfl
  · have h : (up j,false) = (up i,false) := inj
      (mem_biUnion.mpr ⟨j,hj,mem_insert_self _ _⟩) hf
      (by rw [(map_incident x j).1,(map_incident x i).1,eq])
    rcases i with p|p|p <;> rcases j with q|q|q <;>
      simp only [siteMap,east,north,Variational.diag,Sum.inr.injEq,reduceCtorEq] at eq
    all_goals
      have hp : q = p := congrArg Prod.fst h
      rw [hp]
  · have h : (down eastStep northStep j,true) = (down eastStep northStep i,true) := inj
      (mem_biUnion.mpr ⟨j,hj,mem_insert_of_mem (mem_singleton_self _)⟩) hf
      (by rw [(map_incident x j).2,(map_incident x i).2,eq])
    rcases i with p|p|p <;> rcases j with q|q|q <;>
      simp only [siteMap,east,north,Variational.diag,Sum.inr.injEq,reduceCtorEq] at eq
    all_goals simp only [down,Prod.mk.injEq,sub_left_inj,and_true] at h; rw [h]

theorem sites_inj {x : Sq L} (inj : Set.InjOn (faceMap x) (faces S)) :
    Set.InjOn (siteMap x) S := by
  intro i hi j hj
  exact faithful_face inj (f := (up j,false)) (mem_biUnion.mpr ⟨j,hj,mem_insert_self _ _⟩)
    ((incidents _ _ j _).mpr (.inl rfl)) i hi

/-! ## Exact physical transfer, without any restriction on entanglement -/

variable [NeZero L]

theorem exchange {x : Sq L} (w : Patch m Δ e)
    (inj : Set.InjOn (faceMap x) (faces w.S)) :
    form (periodicSum (ex L) (ey L) (interaction Δ)) (lift w.S (siteMap x) w.p) =
      ∑ f ∈ faces w.S, value w.S w.p Δ f := by
  rw [periodicSum,Plateau.form_sum,
    ← sum_subset (subset_univ ((faces w.S).image (faceMap x))) (fun _ _ a => w.outside x a),
    sum_image inj]
  apply sum_congr rfl
  intro f hf
  have l := faithful_face inj hf (i := first northStep f) (.inl rfl)
  have r := faithful_face inj hf (i := second eastStep f) (.inr (.inl rfl))
  have k := faithful_face inj hf (i := third f) (.inr (.inr rfl))
  have dj := sites_inj inj
  obtain ⟨i,j,t⟩ := map_triangle x f
  have ne := Plateau.all_different (ex L) (ey L) (faceMap x f)
  rw [i,j,t] at ne
  rw [i,j,t,tri,form_add,form_add,lift_bond dj w.supported l r ne.1,
      lift_bond dj w.supported r k ne.2.1,lift_bond dj w.supported k l ne.2.2]
  rfl

/-- Pull back the entire wave at once. Zero extension off the chart
ensures that raising and number operators agree on the boundary too. -/
theorem open_chart {x : Sq L} (d : 3 ∣ L)
    (mono : ∀ p ∈ C, ink p = 0) (cover : Covers eastStep northStep C S)
    (inj : Set.InjOn (point x) C)
    (p : State (Spins (Sq L))) (supp : On (S.image (siteMap x)) p)
    (norm : mass p = 1) (sec : Sector (C.card + m) p) :
    ∃ w : Patch m Δ (cost (ex L) (ey L) Δ (1+2*Δ) p),
      w.C = C ∧ w.S = S ∧ lift S (siteMap x) w.p = p := by
  have fi := face_inj_of_centres d mono cover inj
  have si := sites_inj fi
  let r : PatchState := fun s => if s ⊆ S then p (s.image (siteMap x)) else 0
  have onS : On S r := by
    intro s hs
    exact of_not_not fun h => hs (if_neg h)
  have eq : lift S (siteMap x) r = p := by
    funext t
    by_cases h : t ⊆ S.image (siteMap x)
    · obtain ⟨s,hs,rfl⟩ := subset_image_iff.mp h
      rw [lift_at si r hs]
      exact if_pos hs
    · rw [lift,if_neg h]
      exact (by_contra fun hn => h (supp t (Ne.symm hn)))
  have nr : weightD S r = 1 := by rw [← lift_mass si,eq,norm]
  have sr : Sector (C.card + m) r := by
    intro s hs
    unfold r
    split
    · rename_i h
      apply sec
      rw [card_image_iff.mpr (show Set.InjOn (siteMap x) s from
        fun _ a _ b => si (h a) (h b))]
      exact hs
    · rfl
  let a := ((C.card+m : ℕ) * weightD S r + ∑ f ∈ faces S, value S r Δ f) / weightD S r
  let w : Patch m Δ a := ⟨C,S,r,mono,cover,onS,sr,nr.symm ▸ zero_lt_one,rfl⟩
  have fe : form flips p = (C.card+m : ℕ) * mass p := by
    apply Plateau.form_eigen (e:=((C.card+m:ℕ) : ℝ))
    exact (sector_number _ p).mp sec
  have exeq : form (periodicSum (ex L) (ey L) (interaction Δ)) p =
      ∑ f ∈ faces S, value S r Δ f := by
    rw [← eq]
    exact exchange w fi
  have ha : cost (ex L) (ey L) Δ (1+2*Δ) p = a := by
    unfold a
    rw [cost,Variational.relative,add_sub_cancel_right,Complex.ofReal_one,one_smul,
      form_add,fe,norm,nr,exeq,add_comm,div_one]
  rw [ha]
  exact ⟨w,rfl,rfl,eq⟩

/-! ## The half-open square and its full complement of ring centres -/

open Kagome.Fixed.Projection (Colour)
open Kagome.Fixed.Projection.Torus (Vertex Edge Direction offset offset_lt band grid colour endpoint)
open LocalSpin (vertex site sample decode)

theorem colour_eq (d : 3 ∣ L) (y : Vertex L) :
    hue d (vertex L y) = ((colour y).val : ZMod 3) := by
  change ZMod.castHom d (ZMod 3) (y.1.val : ZMod L) -
    ZMod.castHom d (ZMod 3) (y.2.val : ZMod L) = _
  rw [map_natCast,map_natCast]
  have h : (y.1.val : ZMod 3) - (y.2.val : ZMod 3) =
      (((y.1.val : ℤ) - y.2.val : ℤ) : ZMod 3) := by push_cast; rfl
  rw [h,← Int.cast_natCast (R := ZMod 3) (colour y).val,ZMod.intCast_eq_intCast_iff']
  unfold colour
  dsimp
  omega

theorem cast_colour_inj {a b : Colour} (h : (a.val : ZMod 3) = b.val) : a = b :=
  Fin.ext (by
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt a.isLt,ZMod.val_natCast_of_lt b.isLt] at e)

omit [NeZero L] in
theorem cast_offset (b y : Fin L) :
    (b.val : ZMod L) + (offset b y : ZMod L) = y.val := by
  rw [← Nat.cast_add]
  unfold Kagome.Fixed.Projection.Torus.offset
  split
  · rw [show b.val + (y.val-b.val) = y.val by omega]
  · rw [show b.val + (L+y.val-b.val) = L+y.val by omega,Nat.cast_add,ZMod.natCast_self,zero_add]

/-- Position in the cut box starting at u. The reference vertex of the
periodic grid is b. The two origins may differ in colour. -/
def unwrap (b : Vertex L) (u : Plane) (y : Sq L) : Plane :=
  u + ((offset b.1 ((vertex L).symm y).1 : ℤ),(offset b.2 ((vertex L).symm y).2 : ℤ))

theorem unwrap_vertex (b : Vertex L) (u : Plane) (y : Vertex L) :
    unwrap b u (vertex L y) = u + ((offset b.1 y.1 : ℤ),(offset b.2 y.2 : ℤ)) := by
  simp [unwrap]

variable {b : Vertex L} {u : Plane} {x : Sq L}

theorem point_unwrap (base : point x u = vertex L b) (y : Sq L) :
    point x (unwrap b u y) = y := by
  obtain ⟨t,rfl⟩ := (vertex L).surjective y
  unfold point at base
  rw [unwrap_vertex,point,map_add,← add_assoc,base]
  apply Prod.ext <;> simp [LocalSpin.vertex_apply,reducePoint,cast_offset]

def Box (L : ℕ) (u z : Plane) : Prop :=
  u.1 ≤ z.1 ∧ z.1 < u.1 + L ∧ u.2 ≤ z.2 ∧ z.2 < u.2 + L

theorem unwrap_box (b : Vertex L) (u : Plane) (y : Sq L) :
    Box L u (unwrap b u y) := by
  obtain ⟨t,rfl⟩ := (vertex L).surjective y
  rw [unwrap_vertex]
  have hx := offset_lt b.1 t.1
  have hy := offset_lt b.2 t.2
  simp only [Box,Prod.fst_add,Prod.snd_add]
  omega

omit [NeZero L] in
theorem box_inj {z w : Plane} (hz : Box L u z) (hw : Box L u w)
    (h : point x z = point x w) : z = w := by
  have hr : reducePoint L (z-u) = reducePoint L (w-u) := by
    rw [map_sub,map_sub,show reducePoint L z = reducePoint L w from add_left_cancel h]
  have hx := (ZMod.intCast_eq_intCast_iff' (z.1-u.1) (w.1-u.1) L).mp (congrArg Prod.fst hr)
  have hy := (ZMod.intCast_eq_intCast_iff' (z.2-u.2) (w.2-u.2) L).mp (congrArg Prod.snd hr)
  unfold Box at hz hw
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hx hy
  exact Prod.ext (by omega) (by omega)

/-- The chosen patch contains one representative of each torus centre. -/
def centres (d : 3 ∣ L) (b : Vertex L) (u : Plane) (x : Sq L) : Finset Plane :=
  (cellsOf (hue d) (hue d x)).image (unwrap b u)

theorem centres_iff (d : 3 ∣ L) (base : point x u = vertex L b) {z : Plane} :
    z ∈ centres d b u x ↔ Box L u z ∧ ink z = 0 := by
  constructor
  · intro hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have e : hue d y = hue d x := (mem_filter.mp hy).2
    refine ⟨unwrap_box b u y,?_⟩
    have h := point_ink d x (unwrap b u y)
    rw [point_unwrap base,e] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  · rintro ⟨hz,he⟩
    refine mem_image.mpr ⟨point x z,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [point_ink,he,add_zero]
    · exact box_inj (unwrap_box _ _ _) hz (point_unwrap base _)

theorem centres_count (d : 3 ∣ L) (base : point x u = vertex L b) :
    (centres d b u x).card = Fintype.card (Spins (Sq L)) / 9 := by
  have hi : Function.Injective (unwrap b u) :=
    Function.LeftInverse.injective (g := point x) (point_unwrap base)
  rw [centres,card_image_of_injective _ hi,Plateau.spin_count (ex L) (hue d) (hue_ex d) (hue d x)]
  omega

/-- Align the chosen torus colour with colour zero on the plane. -/
theorem align (d : 3 ∣ L) (b : Vertex L) (a : Colour) :
    ∃ (x : Sq L) (u : Plane), point x u = vertex L b ∧ hue d x = (a.val : ZMod 3) := by
  let c := hue d (vertex L b) - (a.val : ZMod 3)
  let u : Plane := (c.val,0)
  have hu : ink u = c := by simp [ink,u,Color3]
  let x := vertex L b - reducePoint L u
  have he : point x u = vertex L b := sub_add_cancel _ _
  refine ⟨x,u,he,?_⟩
  have h := point_ink d x u
  rw [he,hu] at h
  exact add_right_cancel (h.symm.trans (show hue d (vertex L b) = (a.val:ZMod 3) + c by
    unfold c; abel))

/-! ## Lifting rings and bridges -/

/-- The three directed edges based at a vertex, and the same directions
specified by their target. -/
def leaving (z : Plane) : Direction → Spins Plane
  | .east => east z
  | .south => north (z - northStep)
  | .northwest => Variational.diag (z - eastStep)

def arriving (z : Plane) : Direction → Spins Plane
  | .east => east (z - eastStep)
  | .south => north z
  | .northwest => Variational.diag (z - northStep)

theorem leaving_mem (z : Plane) (v : Direction) :
    leaving z v ∈ ringSites eastStep northStep z := by
  cases v <;> simp [leaving,ringSites]

theorem arriving_mem (z : Plane) (v : Direction) :
    arriving z v ∈ ringSites eastStep northStep z := by
  cases v <;> simp [arriving,ringSites]

theorem leaving_eq (base : point x u = vertex L b) (j : Edge L) :
    siteMap x (leaving (unwrap b u (vertex L j.1)) j.2) = site L j := by
  have h := point_unwrap base (vertex L j.1)
  unfold point at h
  rcases j with ⟨y,v⟩
  cases v <;> simp [leaving,siteMap,east,north,Variational.diag,site,point,
    reduce_e,reduce_n,← add_sub_assoc,h]

theorem arriving_eq (base : point x u = vertex L b) (j : Edge L) :
    siteMap x (arriving (unwrap b u (vertex L (endpoint j))) j.2) = site L j := by
  have h := point_unwrap base (vertex L (endpoint j))
  unfold point at h
  rcases j with ⟨y,v⟩
  cases v <;> simp [arriving,siteMap,east,north,Variational.diag,site,point,
    reduce_e,reduce_n,← add_sub_assoc,endpoint,LocalSpin.vertex_east,LocalSpin.vertex_north,
    LocalSpin.vertex_south,LocalSpin.vertex_west] at h ⊢ <;> simp [h]

theorem in_centres (d : 3 ∣ L) (b : Vertex L) (u : Plane)
    {a : Colour} (ha : hue d x = (a.val : ZMod 3)) {y : Vertex L} (hy : colour y = a) :
    unwrap b u (vertex L y) ∈ centres d b u x := by
  apply mem_image_of_mem
  exact mem_filter.mpr ⟨mem_univ _,by rw [colour_eq,ha,hy]⟩

theorem zero_corner (f : Cells Plane) :
    ∃ z, Corner eastStep northStep f z ∧ ink z = 0 := by
  have h := Plateau.corner eastStep northStep ink ink_e ink_n 0 f
  rcases f with ⟨y,t⟩
  cases t <;> rcases h with ⟨h,-⟩|⟨h,-⟩|⟨h,-⟩ <;>
    refine ⟨_,?_,h⟩ <;> simp [Corner,source,first,second,third,add_comm,add_left_comm]

omit [NeZero L] in
private theorem far {t : ℕ} (h : ¬ band L t) (ht : t < L) : 4 < t ∧ t + 4 < L := by
  have h0 : ¬ (t ≤ 0 * L + 4 ∧ 0 * L ≤ t + 4) := fun k => h ⟨0,k⟩
  have h1 : ¬ (t ≤ 1 * L + 4 ∧ 1 * L ≤ t + 4) := fun k => h ⟨1,k⟩
  simp only [zero_mul,one_mul] at h0 h1
  omega

omit [NeZero L] in
theorem corner_inside {z p : Plane} {v : Direction} {f : Cells Plane}
    (hx : u.1 + 4 < z.1 ∧ z.1 + 4 < u.1 + L) (hy : u.2 + 4 < z.2 ∧ z.2 + 4 < u.2 + L)
    (hi : (torus eastStep northStep).onFace f (leaving z v))
    (hc : Corner eastStep northStep f p) : Box L u p := by
  rcases (incidents _ _ _ _).mp hi with rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> cases v <;>
      simp [Box,up,down,leaving,east,north,Variational.diag,eastStep,northStep] <;> omega

/-- Off the grid both faces have their chosen corners strictly inside
the same square. This applies in particular to any surviving bridge. -/
theorem guard_interior (d : 3 ∣ L) (base : point x u = vertex L b)
    {j : Edge L} (hg : ¬ grid L b j.1) :
    Guards eastStep northStep (centres d b u x) (leaving (unwrap b u (vertex L j.1)) j.2) := by
  have hx := far (fun h => hg (.inl h)) (offset_lt b.1 j.1.1)
  have hy := far (fun h => hg (.inr h)) (offset_lt b.2 j.1.2)
  intro f hi
  obtain ⟨p,hp,hz⟩ := zero_corner f
  refine ⟨p,(centres_iff d base).mpr ⟨corner_inside ?_ ?_ hi hp,hz⟩,hp⟩
  all_goals rw [unwrap_vertex]; simp only [Prod.fst_add,Prod.snd_add]; omega

open scoped Classical

/-- Keep the whole lifted rings. Every additional site is lifted from an
edge based outside the grid, so both of its faces are guarded. -/
def sites (d : 3 ∣ L) (b : Vertex L) (u : Plane) (x : Sq L) : Finset (Spins Plane) :=
  Variational.rings eastStep northStep (centres d b u x) ∪
    (univ.filter (fun j : Edge L => ¬ grid L b j.1)).image
      (fun j => leaving (unwrap b u (vertex L j.1)) j.2)

theorem guarded (d : 3 ∣ L) (base : point x u = vertex L b) :
    Covers eastStep northStep (centres d b u x) (sites d b u x) := by
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact rings_covers _ _ _ i h
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact guard_interior d base (mem_filter.mp hj).2

/-- A frozen bridge has no occupied amplitude. It is enough to check
only the grid membership of the source of the directed edge. -/
def EmptyBridges (b : Vertex L) (a : Colour) (p : State (Spins (Sq L))) : Prop :=
  ∀ j : Edge L, grid L b j.1 → colour j.1 ≠ a → colour (endpoint j) ≠ a → Frozen (site L j) p

theorem supported (d : 3 ∣ L) (base : point x u = vertex L b)
    {a : Colour} (ha : hue d x = (a.val : ZMod 3)) {p : State (Spins (Sq L))}
    (empty : EmptyBridges b a p) : On ((sites d b u x).image (siteMap x)) p := by
  intro t ht i hi
  obtain ⟨j,rfl⟩ := (site L).surjective i
  by_cases hs : colour j.1 = a
  · refine mem_image.mpr ⟨_,mem_union_left _ ?_,leaving_eq base j⟩
    exact mem_biUnion.mpr ⟨_,in_centres d b u ha hs,leaving_mem _ _⟩
  by_cases he : colour (endpoint j) = a
  · refine mem_image.mpr ⟨_,mem_union_left _ ?_,arriving_eq base j⟩
    exact mem_biUnion.mpr ⟨_,in_centres d b u ha he,arriving_mem _ _⟩
  have hg : ¬ grid L b j.1 := fun h => ht (empty j h hs he t hi)
  refine mem_image.mpr ⟨_,mem_union_right _ ?_,leaving_eq base j⟩
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hg⟩,rfl⟩

/-- Open a torus at an arbitrary translated grid and chosen colour.
The patch has exactly q centres and its complete wave maps back to the
given state. No minimizing or product assumption is needed. -/
theorem open_state (d : 3 ∣ L) (Δ : ℝ) (p : State (Spins (Sq L))) (norm : mass p = 1)
    (sec : Sector (Fintype.card (Spins (Sq L)) / 9 + m) p)
    {a : Colour} (empty : EmptyBridges b a p) :
    ∃ (x : Sq L) (w : Patch m Δ (cost (ex L) (ey L) Δ (1+2*Δ) p)),
      w.C.card = Fintype.card (Spins (Sq L)) / 9 ∧ lift w.S (siteMap x) w.p = p := by
  obtain ⟨x,u,base,ha⟩ := align d b a
  have hc := centres_count d base
  rw [← hc] at sec
  have mono : ∀ z ∈ centres d b u x, ink z = 0 := fun _ h => ((centres_iff d base).mp h).2
  have inj : Set.InjOn (point x) (centres d b u x) :=
    fun _ h _ k => box_inj ((centres_iff d base).mp h).1 ((centres_iff d base).mp k).1
  obtain ⟨w,hw,hs,he⟩ := open_chart (Δ := Δ) d mono (guarded d base) inj p
    (supported d base ha empty) norm sec
  exact ⟨x,w,by rw [hw,hc],by rw [hs]; exact he⟩

/-! ## From the localization projector to a physical patch -/

open Convergence (Ready Representative)
open Localization (Wave energy)

theorem decode_empty {a : Colour} {ξ : Wave L} (h : Ready L m b a ξ) :
    EmptyBridges b a (decode ξ) := by
  intro j hg hs he t ht
  let s := (sample L).symm t
  have hj : s j = true := (LocalSpin.site_mem s j).mp (by simp [s,ht])
  change ξ s = 0
  by_contra hn
  have h0 := h.empty_bridge (j := j) hn hg (.inl rfl) hs he
  simp [hj] at h0

/-- Every nonzero normalized projected branch at the full grid period
is itself a finite plane trial with exactly the same physical cost. -/
theorem open_ready (Δ : ℝ) {n m : ℕ} {b : Vertex (side n)} {a : Colour} {ξ : Wave (side n)}
    (h : Ready (side n) m b a ξ) :
    cost (ex (side n)) (ey (side n)) Δ (1+2*Δ) (decode ξ) ∈ plane m Δ := by
  have sec := LocalSpin.decode_sector ξ h.number
  rw [Convergence.ring_count] at sec
  obtain ⟨_,w,_,_⟩ := open_state (side_three n) Δ (decode ξ)
    ((LocalSpin.decode_mass ξ).trans h.normalized) sec (decode_empty h)
  exact ⟨w⟩

/-- In the representative interface the only energy input to physical
transport is identification of the local form with the XXZ form. -/
theorem transport (Δ : ℝ) {B X A : ℝ}
    (r : Representative (side n) (side n) m B X A e)
    (eq : ∀ ξ, energy r.K ξ =
      cost (ex (side n)) (ey (side n)) Δ (1+2*Δ) (decode ξ)) :
    r.Transport (· ∈ plane m Δ) := by
  intro b a h
  rw [eq]
  exact open_ready Δ h

end Kagome.Endpoint.Opening
