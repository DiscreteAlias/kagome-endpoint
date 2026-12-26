import Kagome.Variational.Transfer
import Kagome.Endpoint.Rate

/-!
Finite plane changes and the periodic fixed-number variational problem.
The finite-chart argument generalizes Variational.Chart and
Variational.Transfer in DiscreteAlias/kagome-plateau, commit 13466015,
to arbitrary finite supports. No uniform diameter assumption is needed.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint
open Spin Finset Variational Filter Topology
open Plateau (Spins Cells first second third form form_add)
open Projection.Periodic

def periodic (n m : ℕ) (Δ : ℝ) : Set ℝ := {e |
  ∃ X, Attains (ex (side n)) (ey (side n)) Δ X (volume n / 9 + m) e}

def E (n m : ℕ) (Δ : ℝ) := sInf (periodic n m Δ)

def faces (S : Finset (Spins Plane)) : Finset (Cells Plane) :=
  S.biUnion (fun i => {(up i,false),(down eastStep northStep i,true)})

def surround (S : Finset (Spins Plane)) : Finset (Spins Plane) :=
  (faces S).biUnion (fun f => {first northStep f,second eastStep f,third f})

def value (S : Finset (Spins Plane)) (p : PatchState) (Δ : ℝ) (f : Cells Plane) : ℝ :=
  localBond S p Δ (first northStep f) (second eastStep f) +
  localBond S p Δ (second eastStep f) (third f) +
  localBond S p Δ (third f) (first northStep f)

/-- A free patch with vacuum off S. Each face touched by S has its colour-zero
corner in C. Missing sites of those rings are frozen. The background outside
C is supplied later by the crystal. No restriction to product states on S. -/
structure Patch (m : ℕ) (Δ e : ℝ) where
  C : Finset Plane
  S : Finset (Spins Plane)
  p : PatchState
  mono : ∀ z ∈ C, (z.1 : ZMod 3) - (z.2 : ZMod 3) = 0
  cover : Covers eastStep northStep C S
  supported : On S p
  sector : Sector (C.card + m) p
  pos : 0 < weightD S p
  energy : ((C.card + m : ℕ) * weightD S p + ∑ f ∈ faces S, value S p Δ f) / weightD S p = e

def plane (m : ℕ) (Δ : ℝ) : Set ℝ := {e | Nonempty (Patch m Δ e)}
def ε (m : ℕ) (Δ : ℝ) := sInf (plane m Δ)

variable {n m L : ℕ} {Δ e : ℝ}

theorem periodic_nonneg (h : -(1/2) ≤ Δ) (he : e ∈ periodic n m Δ) : 0 ≤ e := by
  obtain ⟨_,p,_,_,_,eq⟩ := he
  exact (saturation_pos _ _ h p).trans_eq eq

theorem side_tends : Tendsto side atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with i hi
  unfold side
  omega

namespace Patch

variable (w : Patch m Δ e)
def domain := w.C ∪ (faces w.S).image Prod.fst ∪ (surround w.S).image up
def radius : ℕ := ∑ z ∈ w.domain, (z.1.natAbs + z.2.natAbs)

theorem bounds {z : Plane} (hz : z ∈ w.domain) :
    z.1.natAbs ≤ w.radius ∧ z.2.natAbs ≤ w.radius := by
  have h : z.1.natAbs + z.2.natAbs ≤ w.radius :=
    single_le_sum (f := fun t : Plane => t.1.natAbs + t.2.natAbs)
      (fun _ _ => Nat.zero_le _) hz
  omega

theorem coord {a b : ℤ} (big : 2*w.radius < L) (ha : a.natAbs ≤ w.radius)
    (hb : b.natAbs ≤ w.radius) (eq : (a : ZMod L) = (b : ZMod L)) : a = b := by
  have eq' : ((a+w.radius:ℤ) : ZMod L) = ((b+w.radius:ℤ) : ZMod L) := by
    push_cast
    rw [eq]
  have h := (ZMod.intCast_eq_intCast_iff' _ _ _).mp eq'
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

variable (x : Sq L)
theorem points (big : 2*w.radius < L) : Set.InjOn (point x) w.domain := by
  intro p hp q hq eq
  have h : reducePoint L p = reducePoint L q := add_left_cancel eq
  exact Prod.ext (w.coord big (w.bounds hp).1 (w.bounds hq).1 (congrArg Prod.fst h))
    (w.coord big (w.bounds hp).2 (w.bounds hq).2 (congrArg Prod.snd h))

theorem centres (big : 2*w.radius < L) : Set.InjOn (point x) w.C :=
  fun _ a _ b => w.points x big (mem_union_left _ (mem_union_left _ a))
    (mem_union_left _ (mem_union_left _ b))

theorem sites (big : 2*w.radius < L) : Set.InjOn (siteMap x) (surround w.S) := by
  intro i a j b eq
  have hu : up i ∈ w.domain := mem_union_right _ (mem_image_of_mem _ a)
  have hv : up j ∈ w.domain := mem_union_right _ (mem_image_of_mem _ b)
  rcases i with p|p|p <;> rcases j with q|q|q <;>
    simp only [siteMap,east,north,Variational.diag,reduceCtorEq,Sum.inl.injEq,Sum.inr.injEq] at eq
  all_goals
    have h : p = q := w.points x big hu hv eq
    rw [h]

theorem faces_inj (big : 2*w.radius < L) : Set.InjOn (faceMap x) (faces w.S) := by
  intro i a j b eq
  have hi : i.1 ∈ w.domain := mem_union_left _ (mem_union_right _ (mem_image_of_mem Prod.fst a))
  have hj : j.1 ∈ w.domain := mem_union_left _ (mem_union_right _ (mem_image_of_mem Prod.fst b))
  exact Prod.ext (w.points x big hi hj (congrArg Prod.fst eq))
    (congrArg (fun f : Cells (Sq L) => f.2) eq)

theorem interior : w.S ⊆ surround w.S := by
  intro i hi
  let f : Cells Plane := (up i,false)
  have m : f ∈ faces w.S := mem_biUnion.mpr ⟨i,hi,mem_insert_self _ _⟩
  refine mem_biUnion.mpr ⟨f,m,?_⟩
  simp only [mem_insert,mem_singleton]
  exact (incidents eastStep northStep i f).mpr (.inl rfl)

theorem inject (big : 2*w.radius < L) : Set.InjOn (siteMap x) w.S :=
  fun _ a _ b => w.sites x big (w.interior a) (w.interior b)

theorem incident {f : Cells (Sq L)} {i : Spins (Sq L)} (mi : i ∈ w.S.image (siteMap x))
    (hi : (torus (ex L) (ey L)).onFace f i) :
    ∃ j ∈ w.S, ∃ g ∈ faces w.S, (torus eastStep northStep).onFace g j ∧ faceMap x g = f := by
  obtain ⟨j,mj,rfl⟩ := mem_image.mp mi
  rcases (incidents _ _ _ _).mp hi with rfl | rfl
  · exact ⟨j,mj,_,mem_biUnion.mpr ⟨j,mj,mem_insert_self _ _⟩,
      (incidents _ _ _ _).mpr (.inl rfl),(map_incident x j).1⟩
  · exact ⟨j,mj,_,mem_biUnion.mpr ⟨j,mj,mem_insert_of_mem (mem_singleton_self _)⟩,
      (incidents _ _ _ _).mpr (.inr rfl),(map_incident x j).2⟩

theorem guarded : Covers (ex L) (ey L) (w.C.image (point x)) (w.S.image (siteMap x)) := by
  intro i mi f hi
  obtain ⟨j,mj,g,_,hj,rfl⟩ := w.incident x mi hi
  obtain ⟨z,hz,h⟩ := w.cover j mj g hj
  refine ⟨_,mem_image_of_mem _ hz,?_⟩
  rcases h with rfl|rfl|rfl
  · left; simp [point,faceMap,reduce_e,add_assoc]
  · right; left; simp [point,faceMap,reduce_n,add_assoc]
  · right; right
    cases h : g.2 <;> simp [point,faceMap,h,reduce_e,reduce_n,add_assoc]

theorem colour (d : 3 ∣ L) (hx : hue d x = 0) {y} (hy : y ∈ w.C.image (point x)) :
    hue d y = 0 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [point,map_add,hx,zero_add]
  change ZMod.castHom d (ZMod 3) (z.1 : ZMod L) - ZMod.castHom d (ZMod 3) (z.2 : ZMod L) = 0
  rw [map_intCast,map_intCast]
  exact w.mono z hz

variable [NeZero L]
theorem local_face (big : 2*w.radius < L) {f : Cells Plane} (hf : f ∈ faces w.S) :
    form (tri (interaction Δ) (first (ey L) (faceMap x f))
      (second (ex L) (faceMap x f)) (third (faceMap x f))) (lift w.S (siteMap x) w.p) =
      value w.S w.p Δ f := by
  have faithful (i) (h : i ∈ ({first northStep f,second eastStep f,third f} : Finset (Spins Plane))) :
      Faithful w.S (siteMap x) i :=
    fun _ b => w.sites x big (w.interior b) (mem_biUnion.mpr ⟨f,hf,h⟩)
  have l := faithful (first northStep f) (by simp)
  have r := faithful (second eastStep f) (by simp)
  have k := faithful (third f) (by simp)
  have d := w.inject x big
  obtain ⟨i,j,t⟩ := map_triangle x f
  have ne := Plateau.all_different (ex L) (ey L) (faceMap x f)
  rw [i,j,t] at ne
  rw [i,j,t,tri,form_add,form_add,lift_bond d w.supported l r ne.1,
      lift_bond d w.supported r k ne.2.1,lift_bond d w.supported k l ne.2.2]
  rfl

theorem outside {f : Cells (Sq L)} (out : f ∉ (faces w.S).image (faceMap x)) :
    form (tri (interaction Δ) (first (ey L) f) (second (ex L) f) (third f))
      (lift w.S (siteMap x) w.p) = 0 := by
  let r := lift w.S (siteMap x) w.p
  have empty {i j : Spins (Sq L)} (ne : i ≠ j) (a : (torus (ex L) (ey L)).onFace f i) :
      form (interaction Δ i j) r = 0 := by
    have fr : Frozen i r := by
      apply (lift_on _ _ _).frozen
      intro hi
      obtain ⟨_,_,g,hg,_,eq⟩ := w.incident x hi a
      exact out (mem_image.mpr ⟨g,hg,eq⟩)
    change (bra r (interaction Δ i j r)).re = 0
    rw [fr.interaction_zero ne,Complex.zero_re]
  obtain ⟨ij,jk,ki⟩ := Plateau.all_different (ex L) (ey L) f
  rw [tri,form_add,form_add,empty ij (.inl rfl),empty jk (.inr (.inl rfl)),
    empty ki (.inr (.inr rfl)),add_zero,add_zero]

theorem exchange (big : 2*w.radius < L) :
    form (periodicSum (ex L) (ey L) (interaction Δ)) (lift w.S (siteMap x) w.p) =
      ∑ f ∈ faces w.S, value w.S w.p Δ f := by
  rw [periodicSum,Plateau.form_sum,
    ← sum_subset (subset_univ ((faces w.S).image (faceMap x))) (fun _ _ a => w.outside x a),
    sum_image (w.faces_inj x big)]
  exact sum_congr rfl fun _ h => w.local_face x big h

/-- Transfer of the whole finite wavefunction, retaining every outward bond. -/
theorem transfer (big : 2*w.radius < L) :
    Attains (ex L) (ey L) Δ (w.S.image (siteMap x)) (w.C.card + m) e := by
  let r := lift w.S (siteMap x) w.p
  have d := w.inject x big
  have norm : mass r = weightD w.S w.p := lift_mass d w.p
  have nz : r ≠ 0 := fun z => w.pos.ne' (norm.symm.trans ((mass_zero r).mpr z))
  have sec : Sector (w.C.card + m) r := lift_sector d w.sector
  have f : form flips r = (w.C.card + m : ℕ) * mass r := by
    apply Plateau.form_eigen (e:=((w.C.card+m:ℕ) : ℝ))
    exact (sector_number _ r).mp sec
  have eq : cost (ex L) (ey L) Δ (1+2*Δ) r =
      (w.C.card + m : ℕ) * weightD w.S w.p + ∑ g ∈ faces w.S, value w.S w.p Δ g := by
    rw [cost,Variational.relative,add_sub_cancel_right,Complex.ofReal_one,one_smul,form_add,f,norm,
      w.exchange x big,add_comm]
  have h := normalize (ex L) (ey L) Δ (lift_on w.S (siteMap x) w.p) sec nz
  rw [eq,norm,w.energy] at h
  exact h

include w in
theorem nonneg (h : -(1/2) ≤ Δ) : 0 ≤ e := by
  let i := 2*w.radius
  have big : 2*w.radius < side i := by unfold side i; omega
  obtain ⟨p,_,_,_,eq⟩ := w.transfer 0 big
  exact (saturation_pos _ _ h p).trans_eq eq

end Patch

theorem plane_nonneg (h : -(1/2) ≤ Δ) (he : e ∈ plane m Δ) : 0 ≤ e := by
  obtain ⟨w⟩ := he
  exact w.nonneg h

theorem conditional_fixed_excess {A B H : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 < m)
    (cuts : ∀ᶠ n in atTop, Cuts A B H m (side n) (periodic n m Δ) (plane m Δ)) :
    (∀ᶠ n in atTop, |E n m Δ - ε m Δ| ≤ rateConstant A B H m / side n) ∧
    Tendsto (fun n => E n m Δ) atTop (𝓝 (ε m Δ)) :=
  rate_and_limit ha hb hm side_tends cuts

end Kagome.Endpoint

