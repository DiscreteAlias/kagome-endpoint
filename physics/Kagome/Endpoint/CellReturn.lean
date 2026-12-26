import Kagome.Endpoint.Limit

/-!
A cell with positive excess can be transported through its plane chart
without any radius margin. Injectivity of its centres suffices, including
for cells adjacent to the seam. Distinct selected cells may contain waves
with different particle numbers.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint.CellReturn
open Spin Finset Variational Filter
open Plateau (Spins form form_add)
open Kagome.Fixed.Packing (Point unpair unpair_injective Repacking slotSide cellRings
  cellSide cellSide_fit cellSide_compatible slotSide_pos)
open Opening (Box ink)
variable {ℓ M L m n : ℕ} {Δ e : ℝ} {C : Finset Plane} {S : Finset (Spins Plane)}
  {u : Plane}

/-- The atlas uses only a half-open square of centres. Site and face
injectivity follow from the monochromatic guard. -/
theorem injection (x : Sq M) (hle : ℓ ≤ M) (box : ∀ z ∈ C, Box ℓ u z) :
    Set.InjOn (point x) C := by
  have fit : ∀ z ∈ C, Box M u z := by
    intro z hz
    have a := box z hz
    unfold Box at *
    omega
  intro z hz w hw h
  exact Opening.box_inj (fit z hz) (fit w hw) h

theorem place (x : Sq L) (box : ∀ z ∈ C, Box ℓ u z) :
    C.image (point (x - reducePoint L u)) ⊆ Density.box ℓ x := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have h := box z hz
  unfold Box at h
  let i : Fin ℓ := ⟨(z.1-u.1).toNat,by omega⟩
  let j : Fin ℓ := ⟨(z.2-u.2).toNat,by omega⟩
  have ei : (i.val : ℤ) = z.1-u.1 := Int.toNat_of_nonneg (by omega)
  have ej : (j.val : ℤ) = z.2-u.2 := Int.toNat_of_nonneg (by omega)
  refine mem_image.mpr ⟨(i,j),mem_univ _,?_⟩
  have eq : ((i.val : ZMod L),(j.val : ZMod L)) = reducePoint L (z-u) := by
    change _ = (((z.1-u.1 : ℤ) : ZMod L),((z.2-u.2 : ℤ) : ZMod L))
    rw [← ei,← ej,Int.cast_natCast,Int.cast_natCast]
  change x + ((i.val : ZMod L),(j.val : ZMod L)) = _
  rw [eq,map_sub,point]
  abel

theorem transfer [NeZero L] (d : 3 ∣ L) (x : Sq L) (w : Patch m Δ e)
    (inj : Set.InjOn (point x) w.C) :
    Attains (ex L) (ey L) Δ (w.S.image (siteMap x)) (w.C.card + m) e := by
  have fi := Opening.face_inj_of_centres d w.mono w.cover inj
  have si := Opening.sites_inj fi
  let r := lift w.S (siteMap x) w.p
  have norm : mass r = weightD w.S w.p := lift_mass si w.p
  have nz : r ≠ 0 := fun z => w.pos.ne' (norm.symm.trans ((mass_zero r).mpr z))
  have sec : Sector (w.C.card + m) r := lift_sector si w.sector
  have f : form flips r = (w.C.card + m : ℕ) * mass r := by
    apply Plateau.form_eigen (e:=((w.C.card+m:ℕ) : ℝ))
    exact (sector_number _ r).mp sec
  have eq : cost (ex L) (ey L) Δ (1+2*Δ) r =
      (w.C.card + m : ℕ) * weightD w.S w.p + ∑ g ∈ faces w.S, value w.S w.p Δ g := by
    rw [cost,Variational.relative,add_sub_cancel_right,Complex.ofReal_one,one_smul,form_add,f,norm,
      Opening.exchange w fi,add_comm]
  have h := normalize (ex L) (ey L) Δ (lift_on w.S (siteMap x) w.p) sec nz
  rw [eq,norm,w.energy] at h
  exact h

/-- The same finite cell placed with a different origin on a different
torus. A deficit cell never needs to enter this argument. -/
theorem move [NeZero L] [NeZero M] (dm : 3 ∣ M) (dl : 3 ∣ L) (x : Sq M) (y : Sq L)
    (hm : ℓ ≤ M) (hl : ℓ ≤ L) (box : ∀ z ∈ C, Box ℓ u z ∧ ink z = 0)
    (cover : Covers eastStep northStep C S) {k : ℕ} (pos : C.card ≤ k)
    (att : Attains (ex M) (ey M) Δ (S.image (siteMap x)) k e) :
    Covers (ex L) (ey L) (C.image (point y)) (S.image (siteMap y)) ∧
    Attains (ex L) (ey L) Δ (S.image (siteMap y)) k e := by
  obtain ⟨p,hs,hn,hk,he⟩ := att
  have kk := Nat.add_sub_of_le pos
  rw [← kk] at hk
  obtain ⟨w,hc,hw,-⟩ := Opening.open_chart (m:=k-C.card) (Δ:=Δ) dm
    (fun z h => (box z h).2) cover (injection x hm (fun z h => (box z h).1)) p hs hn hk
  have inj : Set.InjOn (point y) w.C := hc.symm ▸ injection y hl (fun z h => (box z h).1)
  have g := w.guarded y
  have a := transfer dl y w inj
  rw [hc,hw] at g
  rw [hc,hw,kk,he] at a
  exact ⟨g,a⟩

theorem count_le [NeZero M] {U : Finset (Spins (Sq M))} {k : ℕ}
    (att : Attains (ex M) (ey M) Δ U k e) : k ≤ U.card := by
  obtain ⟨p,hp,hn,hs,-⟩ := att
  by_contra! hx
  have zero : p = 0 := by
    funext s
    by_contra h
    exact h (hs s (ne_of_lt (lt_of_le_of_lt (card_le_card (hp s h)) hx)))
  rw [(mass_zero p).mpr zero] at hn
  exact zero_ne_one hn

end Kagome.Endpoint.CellReturn
