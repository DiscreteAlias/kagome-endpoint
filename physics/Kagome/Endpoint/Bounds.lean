import Kagome.Endpoint.Embed
import Kagome.Certificate.Ledger

/-!
The finite and thermodynamic widths are those of Variational.Width.
The variational step and passage to the limit below do not require
the fixed-excess convergence result.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Kagome.Endpoint
open Spin Finset Variational Filter Topology
open Certificate Certificate.Packet
variable {n : ℕ} {Δ e : ℝ}

theorem finite_le_cost (h : -(1/2) ≤ Δ) (trial : e ∈ periodic n 1 Δ) :
    finiteWidth n Δ ≤ e := by
  obtain ⟨X,att⟩ := trial
  apply csSup_le
  · exact ⟨0,le_rfl,sub_eq_zero.mpr (at_zero _ _ h)⟩
  · intro μ hm
    have a : difference n Δ μ ≤ (1:ℕ) * (e-μ) :=
      variational (m:=1) (ε:=e) μ (X:=X) (by simpa only [Nat.cast_one,one_mul] using att)
    rw [hm.2,Nat.cast_one,one_mul] at a
    exact sub_nonneg.mp a

theorem finite_le_E (h : -(1/2) ≤ Δ) (hne : (periodic n 1 Δ).Nonempty) :
    finiteWidth n Δ ≤ E n 1 Δ := le_csInf hne fun _ ht => finite_le_cost h ht

/-- The patch size is fixed before taking the large-period limit. -/
theorem bulk_le_patch (h : -(1/2) ≤ Δ) (w : Patch 1 Δ e) : bulkWidth Δ ≤ e := by
  obtain ⟨b,r,hb,h3,fit⟩ := w.fits
  refine csSup_le ⟨0,zero_agrees h⟩ ?_
  intro μ hm
  by_contra! lt
  have neg : (e-μ)/(3*(b:ℝ)^2) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr lt) (by positivity)
  obtain ⟨N,big⟩ := eventually_atTop.1 (hm.2.eventually (lt_mem_nhds neg))
  obtain ⟨i,hi,m,hp,vol,X,trial⟩ := Density.exact_density hb h3 fit N
  have step : difference i Δ μ ≤ m * (e - μ) := variational μ trial
  have den : (volume i : ℝ) = 3 * (b:ℝ)^2 * m := by rw [vol]; push_cast; rfl
  have upper : difference i Δ μ / volume i ≤ (e-μ)/(3*(b:ℝ)^2) := by
    rw [den,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right step (by positivity : 0 ≤ 3*(b:ℝ)^2)).trans_eq (by ring)
  exact (not_lt_of_ge upper) (big i hi)

theorem bulk_le_plane (h : -(1/2) ≤ Δ) (hne : (plane 1 Δ).Nonempty) :
    bulkWidth Δ ≤ ε 1 Δ := by
  apply le_csInf hne
  rintro e ⟨w⟩
  exact bulk_le_patch h w

def squareMean (f : Columns → ℤ) (ds : List (Pos × Columns)) (k : ℕ) : ℝ :=
  (translatedSum f k ds : ℝ) / ((k:ℝ) * k)

def price (s : Sheet) (Δ : ℝ) : ℝ := ((s.H:ℝ) + Δ*s.P)/(2*s.D)
def packetPrice (s : Sheet) (Δ : ℝ) (k : ℕ) : ℝ :=
  (squareMean Columns.h s.entries k + Δ*squareMean Columns.p s.entries k)/(2*s.D)

theorem shifts_fit (ds : List (Pos × Columns)) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∈ ds, z.1.x.natAbs ≤ k ∧ z.1.y.natAbs ≤ k := by
  induction ds with
  | nil => simp
  | cons z zs ih =>
    filter_upwards [ih,eventually_ge_atTop z.1.x.natAbs,eventually_ge_atTop z.1.y.natAbs]
      with k tail x y
    exact List.forall_mem_cons.mpr ⟨⟨x,y⟩,tail⟩

theorem squareMean_tends (f : Columns → ℤ) (ds : List (Pos × Columns)) :
    Tendsto (squareMean f ds) atTop (𝓝 (total f ds : ℝ)) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlin : Tendsto (fun k : ℕ => (linear f ds : ℝ) / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hc : Tendsto (fun k : ℕ => (constant f ds : ℝ) / k / k) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop ht).div_atTop ht
  have whole := ((tendsto_const_nhds (x:=(total f ds:ℝ))).add hlin).add hc
  rw [add_zero,add_zero] at whole
  apply whole.congr'
  filter_upwards [shifts_fit ds,eventually_gt_atTop 0] with k hk hp
  unfold squareMean
  rw [packet_polynomial _ _ _ hk]
  push_cast
  field_simp

theorem packetPrice_tends (s : Sheet) (Δ : ℝ) :
    Tendsto (packetPrice s Δ) atTop (𝓝 (price s Δ)) :=
  ((squareMean_tends Columns.h s.entries).add
    ((tendsto_const_nhds (x:=Δ)).mul (squareMean_tends Columns.p s.entries))).div_const _

/-- A concrete obligation left by the finite contraction. It asks for an
unnormalized physical state. Only the constant and linear parts of its
energy have to be matched. The same state then works at every anisotropy. -/
def unscaled (C : Finset Plane) (S : Finset (Plateau.Spins Plane))
    (p : PatchState) (Δ : ℝ) : ℝ :=
  (C.card + 1 : ℕ) * weightD S p + ∑ f ∈ faces S, value S p Δ f

structure PacketRealization (s : Sheet) (k : ℕ) where
  C : Finset Plane
  S : Finset (Plateau.Spins Plane)
  p : PatchState
  scale : ℝ
  pos : 0 < scale
  mono : ∀ z ∈ C, (z.1 : ZMod 3) - (z.2 : ZMod 3) = 0
  cover : Covers eastStep northStep C S
  supported : On S p
  sector : Sector (C.card + 1) p
  norm : weightD S p = scale * (k:ℝ) * k * s.D
  hopping : 2 * unscaled C S p 0 = scale * translatedSum Columns.h k s.entries
  density : 2 * (unscaled C S p 1 - unscaled C S p 0) =
    scale * translatedSum Columns.p k s.entries

theorem affine (C : Finset Plane) (S : Finset (Plateau.Spins Plane)) (p : PatchState) (d : ℝ) :
    unscaled C S p d = unscaled C S p 0 + d * (unscaled C S p 1 - unscaled C S p 0) := by
  have aux (i j : Plateau.Spins Plane) :
      localBond S p d i j =
        localBond S p 0 i j + d * (localBond S p 1 i j - localBond S p 0 i j) := by
    simp only [localBond,Complex.ofReal_zero,Complex.ofReal_one,zero_mul,one_mul,add_zero,
      Complex.add_re,Complex.re_ofReal_mul]
    ring
  have hv (f : Plateau.Cells Plane) :
      value S p d f = value S p 0 f + d * (value S p 1 f - value S p 0 f) := by
    unfold value
    rw [aux,aux,aux]
    ring
  unfold unscaled
  simp only [hv,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  ring

variable {s : Sheet} {k : ℕ}

def PacketRealization.patch (r : PacketRealization s k) (hd : 0 < s.D) (hk : 0 < k) (d : ℝ) :
    Patch 1 d (packetPrice s d k) where
  C := r.C
  S := r.S
  p := r.p
  mono := r.mono
  cover := r.cover
  supported := r.supported
  sector := r.sector
  pos := by rw [r.norm]; have := r.pos; positivity
  energy := by
    change unscaled r.C r.S r.p d / weightD r.S r.p = _
    have h : 2 * unscaled r.C r.S r.p d =
        r.scale * (translatedSum Columns.h k s.entries + d * translatedSum Columns.p k s.entries) := by
      rw [affine]
      have eq := congrArg (d * ·) r.density
      linarith [r.hopping]
    unfold packetPrice squareMean
    rw [r.norm]
    have := r.pos
    field_simp
    linarith

/-- A single fixed packet at any size already gives a bulk upper bound. -/
theorem bulk_packet (h : -(1/2) ≤ Δ) (hd : 0 < s.D) (hk : 0 < k)
    (r : PacketRealization s k) :
    bulkWidth Δ ≤ packetPrice s Δ k := bulk_le_patch h (r.patch hd hk Δ)

theorem upper_from_packets (h : -(1/2) ≤ Δ) (hd : 0 < s.D)
    (states : ∀ᶠ k in atTop, Nonempty (PacketRealization s k)) :
    bulkWidth Δ ≤ ε 1 Δ ∧ ε 1 Δ ≤ price s Δ := by
  have cost : ∀ᶠ k in atTop, packetPrice s Δ k ∈ plane 1 Δ := by
    filter_upwards [states,eventually_gt_atTop 0] with k he hk
    exact ⟨he.some.patch hd hk Δ⟩
  obtain ⟨k,hk⟩ := cost.exists
  refine ⟨bulk_le_plane h ⟨_,hk⟩,?_⟩
  exact ge_of_tendsto (packetPrice_tends s Δ) (cost.mono fun _ hmem =>
    csInf_le ⟨0,fun _ hp => plane_nonneg h hp⟩ hmem)

theorem small_positive : 0 < small.D := small_price.1
theorem large_positive : 0 < large.D := large_price.1

theorem small_price_real : price small 1 = 444281162/2700549781 := by
  unfold price
  rw [small_data.2.1,small_data.2.2.1,small_data.2.2.2]
  norm_num

theorem large_price_real : price large 1 = 36264323207558/284487583090485 := by
  unfold price
  rw [large_data.2.1,large_data.2.2.1,large_data.2.2.2]
  norm_num

theorem add_columns (ds : List (Pos × Columns)) (k : ℕ) :
    translatedSum Columns.h k ds + translatedSum Columns.p k ds =
      translatedSum isotropic k ds := by
  simp only [packet_sum]
  induction ds with
  | nil => simp
  | cons a ds ih =>
    simp only [List.map_cons,List.sum_cons,isotropic,mul_add]
    simp only [isotropic,mul_add] at ih
    omega

theorem packet_one (s : Sheet) (k : ℕ) :
    packetPrice s 1 k = (s.twice k : ℝ) / (2*s.D*k*k) := by
  unfold packetPrice squareMean Sheet.twice
  rw [one_mul,← add_div,← Int.cast_add,add_columns,div_div]
  congr 1
  ring

theorem large_polynomial {k : ℕ} (hk : 3 ≤ k) :
    packetPrice large 1 k =
      (11894698012079024 * (k:ℝ) * k + 72571864321119408 * k - 22099609506818148) /
        (2 * 46655963626839540 * k * k) := by
  rw [packet_one,large_square hk,large_data.2.1]
  push_cast
  rfl

theorem bulk_35 (r : PacketRealization large 35) : bulkWidth 1 < 3/20 := by
  apply lt_of_le_of_lt (bulk_packet (by norm_num) large_positive (by decide) r)
  rw [large_polynomial (by decide : 3 ≤ 35)]
  norm_num

theorem bulk_28208 (r : PacketRealization large 28208) : bulkWidth 1 < 51/400 := by
  apply lt_of_le_of_lt (bulk_packet (by norm_num) large_positive (by decide) r)
  rw [large_polynomial (by decide : 3 ≤ 28208)]
  norm_num

theorem bulk_100000 (r : PacketRealization large 100000) : bulkWidth 1 < 51/400 := by
  apply lt_of_le_of_lt (bulk_packet (by norm_num) large_positive (by decide) r)
  rw [large_polynomial (by decide : 3 ≤ 100000)]
  norm_num

theorem upper_small (r : ∀ᶠ k in atTop, Nonempty (PacketRealization small k)) :
    bulkWidth 1 ≤ ε 1 1 ∧ ε 1 1 ≤ 444281162/2700549781 ∧ (444281162/2700549781:ℝ) < 1/6 := by
  obtain ⟨a,b⟩ := upper_from_packets (Δ:=1) (by norm_num) small_positive r
  exact ⟨a,b.trans_eq small_price_real,by norm_num⟩

theorem upper_large (r : ∀ᶠ k in atTop, Nonempty (PacketRealization large k)) :
    bulkWidth 1 ≤ ε 1 1 ∧ ε 1 1 ≤ 36264323207558/284487583090485 ∧
    (36264323207558/284487583090485:ℝ) < 51/400 := by
  obtain ⟨a,b⟩ := upper_from_packets (Δ:=1) (by norm_num) large_positive r
  exact ⟨a,b.trans_eq large_price_real,by norm_num⟩

end Kagome.Endpoint

