module

public import css_gwp.Caloric.Evolution
public import css_gwp.Caloric.ScalarData
public import css_gwp.Magnetic.HeatEquation
public import css_gwp.Magnetic.ParabolicBochner
public import css_gwp.Magnetic.Parabolic.DiffConnection
public import css_gwp.Magnetic.HelmholtzTransport.Basic
public import css_gwp.Magnetic.YangMillsHeatFlow
import css_gwp.Magnetic.Covariant.Iterated

/-!
# The magnetic potential of a caloric solution with data in Coulomb gauge

If `∂_1 Ā_1 + ∂_2 Ā_2 = 0` then `∂^ℓ A_ℓ(s) = 0` for every heat-time, and hence each component
`A_k` solves the linear heat equation: `A_k(s) = e^{sΔ} Ā_k`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat HelmholtzTransport

variable {T : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}

/-- The component `A_k` on heat-time × space. -/
private noncomputable def coulComp (A : HPlane → HPlane →L[ℝ] ℝ) (k : Fin 2) (z : HPlane) : ℝ :=
  A z (ex k)

/-- The divergence `∂^ℓ A_ℓ`. -/
private noncomputable def coulDiv (A : HPlane → HPlane →L[ℝ] ℝ) (z : HPlane) : ℝ :=
  ∑ m, fderiv ℝ (coulComp A m) z (ex m)

private lemma coul_smooth (h : IsCaloricFlow T X A φ) (k : Fin 2) :
    ContDiffOn ℝ ∞ (coulComp A k) (slab T) :=
  h.ym.smooth.clm_apply contDiffOn_const

private lemma coul_fderiv_smooth {U : HPlane → ℝ} (hU : ContDiffOn ℝ ∞ U (slab T)) (v : HPlane) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ U z v) (slab T) :=
  (hU.fderiv_of_isOpen (isOpen_slab T) (by simp)).clm_apply contDiffOn_const

private lemma coul_symm {U : HPlane → ℝ} (hU : ContDiffOn ℝ ∞ U (slab T)) {z : HPlane}
    (hz : z ∈ slab T) (v w : HPlane) :
    fderiv ℝ (fun y => fderiv ℝ U y v) z w = fderiv ℝ (fun y => fderiv ℝ U y w) z v :=
  fderiv_apply_comm ((contDiffOn_infty.1 hU 2).contDiffAt ((isOpen_slab T).mem_nhds hz)) w v

private lemma coul_diff {U : HPlane → ℝ} (hU : ContDiffOn ℝ ∞ U (slab T)) {z : HPlane}
    (hz : z ∈ slab T) : DifferentiableAt ℝ U z :=
  (hU.contDiffAt ((isOpen_slab T).mem_nhds hz)).differentiableAt (by simp)

private lemma coulDiv_smooth (h : IsCaloricFlow T X A φ) :
    ContDiffOn ℝ ∞ (coulDiv A) (slab T) :=
  ContDiffOn.sum fun m _ => coul_fderiv_smooth (coul_smooth h m) (ex m)

/-- `∂_s ∂^ℓ A_ℓ = 0`. -/
private lemma coulDiv_es (h : IsCaloricFlow T X A φ) {z : HPlane} (hz : z ∈ slab T) :
    fderiv ℝ (coulDiv A) z es = 0 := by
  have e1 : fderiv ℝ (coulDiv A) z =
      ∑ m, fderiv ℝ (fun y => fderiv ℝ (coulComp A m) y (ex m)) z := by
    have : coulDiv A = fun y => ∑ m, fderiv ℝ (coulComp A m) y (ex m) := rfl
    rw [this, fderiv_fun_sum fun m _ => coul_diff (coul_fderiv_smooth (coul_smooth h m) _) hz]
  have e2 : ∀ m : Fin 2, fderiv ℝ (fun y => fderiv ℝ (coulComp A m) y (ex m)) z es =
      fderiv ℝ (curv A es (ex m)) z (ex m) := by
    intro m
    rw [coul_symm (coul_smooth h m) hz]
    have e : (fun y => fderiv ℝ (coulComp A m) y es) =ᶠ[𝓝 z] curv A es (ex m) := by
      filter_upwards [(isOpen_slab T).mem_nhds hz] with y hy
      have h0 : (fun w => A w es) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_slab T).mem_nhds hy] with w hw using h.caloric w hw
      rw [curv, h0.fderiv_eq]
      simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, sub_zero]
      rfl
    rw [e.fderiv_eq]
  rw [e1, sum_apply, Finset.sum_congr rfl fun m _ => e2 m]
  exact curv_es_div_free h.ym hz

private lemma coulDiv_const (h : IsCaloricFlow T X A φ) {s s' : ℝ} (hs : s ∈ Ioo 0 T)
    (hs' : s' ∈ Ioo 0 T) (x : Plane) : coulDiv A (s, x) = coulDiv A (s', x) := by
  have hd : ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => coulDiv A (r, x)) 0 r := by
    intro r hr
    have h1 := hasDerivAt_slice_of_contDiffOn (coulDiv_smooth h) hr x
    rwa [coulDiv_es h (mem_slab.2 hr)] at h1
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs hs'

/-- `∂^ℓ A_ℓ = 0` on the slab for data in Coulomb gauge. -/
private lemma coulDiv_eq_zero (h : IsCaloricFlow T X A φ) (hC : X.IsCoulomb) {z : HPlane}
    (hz : z ∈ slab T) : coulDiv A z = 0 := by
  obtain ⟨s0, x0⟩ := z
  have hs0 : s0 ∈ Ioo 0 T := mem_slab.1 hz
  have hT : 0 < T := hs0.1.trans hs0.2
  have hcd : Continuous fun x => coulDiv A (s0, x) :=
    continuous_slice_of_continuousOn_slab (coulDiv_smooth h).continuousOn hs0
  suffices ∀ᵐ x : Plane, coulDiv A (s0, x) = 0 by
    exact congrFun ((hcd.ae_eq_iff_eq volume continuous_const).1 this) x0
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hcd.locallyIntegrable fun ψ hψ hψc => ?_
  have hK : IsCompact (tsupport ψ) := hψc
  have : IsFiniteMeasure (volume.restrict (tsupport ψ)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hψd : ∀ m : Fin 2, Continuous fun x => fderiv ℝ ψ x (e m) := fun m =>
    (contDiff_dirD hψ (e m)).continuous
  have hψ0 : ∀ (m : Fin 2) (x : Plane), x ∉ tsupport ψ → fderiv ℝ ψ x (e m) = 0 := by
    intro m x hx
    rw [fderiv_of_notMem_tsupport ℝ hx]
    rfl
  -- the pairing at positive heat-times
  have hpair : ∀ s ∈ Ioo 0 T, ∫ x, ψ x • coulDiv A (s0, x) =
      -∑ m, ∫ x, fderiv ℝ ψ x (e m) * coulComp A m (s, x) := by
    intro s hs
    have ha : ∀ m : Fin 2, ContDiff ℝ ∞ fun x => coulComp A m (s, x) := fun m =>
      contDiff_slice_of_slab hs (coul_smooth h m)
    have i2 : ∀ m : Fin 2, Integrable
        (fun x => ψ x * fderiv ℝ (fun x => coulComp A m (s, x)) x (e m)) := fun m =>
      (hψ.continuous.mul (contDiff_dirD (ha m) (e m)).continuous).integrable_of_hasCompactSupport
        hψc.mul_right
    have e1 : ∀ x, coulDiv A (s0, x) =
        ∑ m, fderiv ℝ (fun x => coulComp A m (s, x)) x (e m) := by
      intro x
      rw [coulDiv_const h hs0 hs x]
      refine Finset.sum_congr rfl fun m _ => ?_
      exact (slice_fderiv (coul_diff (coul_smooth h m) (mem_slab.2 hs)) m).symm
    simp only [smul_eq_mul, e1, Finset.mul_sum]
    rw [integral_finsetSum _ fun m _ => i2 m, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_fderiv_mul_eq hψ hψc (ha m), neg_neg]
  -- the limit at heat-time zero
  have hlim : ∀ m : Fin 2, Tendsto (fun s => ∫ x, fderiv ℝ ψ x (e m) * coulComp A m (s, x))
      (𝓝[>] 0) (𝓝 (∫ x, fderiv ℝ ψ x (e m) * X.a m x)) := by
    intro m
    obtain ⟨M, hM⟩ := (hψd m).bounded_above_of_compact_support
      (HasCompactSupport.intro hK (hψ0 m))
    have hr : ∀ (g : Plane → ℝ), ∫ x, fderiv ℝ ψ x (e m) * g x =
        ∫ x in tsupport ψ, fderiv ℝ ψ x (e m) * g x := fun g =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hψ0 m x hx, zero_mul]).symm
    simp only [hr]
    have hmem : MemLp (X.a m) 1 (volume.restrict (tsupport ψ)) :=
      ((X.memLp_a m).restrict _).mono_exponent (by norm_num)
    have hsl : ∀ s ∈ Ioo 0 T, Continuous fun x => coulComp A m (s, x) := fun s hs =>
      continuous_slice_of_continuousOn_slab (coul_smooth h m).continuousOn hs
    have hbd : ∀ (g : Plane → ℝ), Integrable g (volume.restrict (tsupport ψ)) →
        Integrable (fun x => fderiv ℝ ψ x (e m) * g x) (volume.restrict (tsupport ψ)) :=
      fun g hg => hg.bdd_mul (hψd m).aestronglyMeasurable (Eventually.of_forall hM)
    refine tendsto_integral_of_L1' (fun x => fderiv ℝ ψ x (e m) * X.a m x) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hT] with s hs
      exact hbd _ (memLp_one_iff_integrable.1 (memLp_restrict_of_continuous (hsl s hs) hK))
    · have h1 := h.trace_a m _ hK
      have h2 : Tendsto (fun s => ENNReal.ofReal M * eLpNorm (fun x => A (s, x) (ex m) - X.a m x)
          1 (volume.restrict (tsupport ψ))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal M * 0)) :=
        ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [Ioo_mem_nhdsGT hT] with s hs
      have hm : AEStronglyMeasurable (fun x => coulComp A m (s, x) - X.a m x)
          (volume.restrict (tsupport ψ)) :=
        (hsl s hs).aestronglyMeasurable.sub hmem.aestronglyMeasurable
      have hm' : AEStronglyMeasurable
          (fun x => fderiv ℝ ψ x (e m) * coulComp A m (s, x) - fderiv ℝ ψ x (e m) * X.a m x)
          (volume.restrict (tsupport ψ)) :=
        ((hψd m).aestronglyMeasurable.mul (hsl s hs).aestronglyMeasurable).sub
          ((hψd m).aestronglyMeasurable.mul hmem.aestronglyMeasurable)
      change eLpNorm (fun x => fderiv ℝ ψ x (e m) * coulComp A m (s, x) -
        fderiv ℝ ψ x (e m) * X.a m x) 1 (volume.restrict (tsupport ψ)) ≤ _
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm' (Eventually.of_forall fun x => ?_) 1
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have h0 : -∑ m, ∫ x, fderiv ℝ ψ x (e m) * X.a m x = 0 := by
    have hw : ∀ m : Fin 2, ∫ x, fderiv ℝ ψ x (e m) * X.a m x = -∫ x, ψ x * X.da m m x :=
      fun m => (X.weak_da m m).2.2 ψ hψ hψc (subset_univ _)
    have hi : ∀ m : Fin 2, Integrable fun x => ψ x * X.da m m x := by
      intro m
      have h1 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψc
      exact h1.integrable_mul (q := 2) (p := 2) (X.memLp_da m m)
    simp only [hw, Finset.sum_neg_distrib, neg_neg]
    rw [← integral_finsetSum _ fun m _ => hi m]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hC] with x hx
    rw [Fin.sum_univ_two, ← mul_add, hx, mul_zero]
    rfl
  have h1 : Tendsto (fun _ : ℝ => ∫ x, ψ x • coulDiv A (s0, x)) (𝓝[>] 0)
      (𝓝 (-∑ m, ∫ x, fderiv ℝ ψ x (e m) * X.a m x)) := by
    refine (tendsto_finsetSum _ fun m _ => hlim m).neg.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    exact (hpair s hs).symm
  rw [h0] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- `∂_s A_k = Δ A_k` on the slab for data in Coulomb gauge. -/
private lemma coul_heat (h : IsCaloricFlow T X A φ) (hC : X.IsCoulomb) (k : Fin 2) {z : HPlane}
    (hz : z ∈ slab T) :
    fderiv ℝ (coulComp A k) z es - lap ex (coulComp A k) z = 0 := by
  have hs : z.1 ∈ Ioo 0 T := mem_slab.1 hz
  have h1 := hasDerivAt_slice_of_contDiffOn (coul_smooth h k) hs z.2
  have h2 := h.hasDerivAt_conn hs z.2 k
  have e1 := h1.unique h2
  have hcurv : ∀ l : Fin 2, fderiv ℝ (curv A (ex l) (ex k)) z (ex l) =
      fderiv ℝ (fun y => fderiv ℝ (coulComp A k) y (ex l)) z (ex l) -
        fderiv ℝ (fun y => fderiv ℝ (coulComp A l) y (ex l)) z (ex k) := by
    intro l
    have e : curv A (ex l) (ex k) = fun y =>
        fderiv ℝ (coulComp A k) y (ex l) - fderiv ℝ (coulComp A l) y (ex k) := rfl
    rw [e, fderiv_fun_sub (coul_diff (coul_fderiv_smooth (coul_smooth h k) _) hz)
      (coul_diff (coul_fderiv_smooth (coul_smooth h l) _) hz), sub_apply,
      coul_symm (coul_smooth h l) hz (ex k) (ex l)]
  have hdiv : ∑ l, fderiv ℝ (fun y => fderiv ℝ (coulComp A l) y (ex l)) z (ex k) = 0 := by
    have e : coulDiv A =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_slab T).mem_nhds hz] with y hy using coulDiv_eq_zero h hC hy
    have h3 : fderiv ℝ (coulDiv A) z =
        ∑ m, fderiv ℝ (fun y => fderiv ℝ (coulComp A m) y (ex m)) z := by
      have : coulDiv A = fun y => ∑ m, fderiv ℝ (coulComp A m) y (ex m) := rfl
      rw [this, fderiv_fun_sum fun m _ => coul_diff (coul_fderiv_smooth (coul_smooth h m) _) hz]
    rw [← sum_apply, ← h3, e.fderiv_eq]
    simp
  have e2 : fderiv ℝ (coulComp A k) z es = lap ex (coulComp A k) z := by
    refine e1.trans ?_
    change ∑ l, fderiv ℝ (curv A (ex l) (ex k)) z (ex l) = _
    rw [Finset.sum_congr rfl fun l _ => hcurv l, Finset.sum_sub_distrib, hdiv, sub_zero]
    rfl
  rw [e2, sub_self]

/-- A uniform `L⁴` bound for `A_k(s)`. -/
private lemma coul_L4 (hT : 0 < T) (h : IsCaloricFlow T X A φ) (k : Fin 2) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 T,
      eLpNorm (fun x : Plane => A (s, x) (ex k)) 4 volume ≤ M := by
  obtain ⟨C, hC⟩ := diff_connection_bounds
  have hcurv0 : ∀ (v w : HPlane) (z : HPlane),
      curv (0 : HPlane → HPlane →L[ℝ] ℝ) v w z = 0 := by
    intro v w z
    simp [curv]
  have hym : IsYMHeatFlow T (0 : HPlane → HPlane →L[ℝ] ℝ) := by
    refine ⟨contDiffOn_const, fun z _ j => ?_⟩
    have e : ∀ l : Fin 2, curv (0 : HPlane → HPlane →L[ℝ] ℝ) (ex l) (ex j) = fun _ => 0 :=
      fun l => funext (hcurv0 _ _)
    simp [hcurv0, e]
  have hmag : magField (0 : HPlane → HPlane →L[ℝ] ℝ) = 0 := funext (hcurv0 _ _)
  have hM : HasMagneticData T (0 : HPlane → HPlane →L[ℝ] ℝ) 0 := by
    refine ⟨by rw [hmag]; exact MemLp.zero, fun K _ => ?_⟩
    simp [hmag]
  have key := hC T A 0 X.F 0 X.a 0 X.da hT h.ym hym h.caloric (fun _ _ => rfl) h.mag hM
    (X.memLp_da 0 1 |>.sub (X.memLp_da 1 0)) MemLp.zero h.trace_a
    (fun j K _ => by simp) (fun j k => by simpa using X.weak_da j k)
  refine ⟨eLpNorm (X.a k) 4 volume +
    C * ENNReal.ofReal (T ^ (1 / 4 : ℝ)) * eLpNorm X.F 2 volume, ?_, fun s hs => ?_⟩
  · have hF : MemLp X.F 2 volume := (X.memLp_da 0 1).sub (X.memLp_da 1 0)
    exact ENNReal.add_ne_top.2 ⟨(X.memLp_a k).eLpNorm_ne_top, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hF.eLpNorm_ne_top⟩
  · have h1 := (key.2 s hs).1 k
    simp only [Pi.zero_apply, zero_apply, sub_zero] at h1
    refine h1.trans ?_
    gcongr
    exacts [hs.1.le, hs.2.le]

lemma integrable_gaussian_plane {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Plane => Real.exp (-c * ‖x‖ ^ 2)) := by
  have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Plane) (b := c)
    (by simpa using hc) 0 0
  refine this.norm.congr (Eventually.of_forall fun x => ?_)
  change ‖Complex.exp _‖ = _
  rw [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

/-- Young's inequality `e |a| ≤ e^{4/3} + |a|⁴` for `e ≥ 0`. -/
private lemma coul_young {w a : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) : w * a ≤ w ^ (4 / 3 : ℝ) + a ^ 4 := by
  have h := Real.young_inequality_of_nonneg hw ha
    (p := 4 / 3) (q := 4) (by constructor <;> norm_num)
  refine h.trans (add_le_add ?_ ?_)
  · exact div_le_self (Real.rpow_nonneg hw _) (by norm_num)
  · rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact div_le_self (pow_nonneg ha _) (by norm_num)

/-- In Coulomb gauge each component of the magnetic potential of a caloric solution is the heat
flow of its datum: `A_k(s) = e^{sΔ} Ā_k`. -/
theorem IsCaloricFlow.conn_eq_heat_of_coulomb (h : IsCaloricFlow T X A φ) (hC : X.IsCoulomb)
    (k : Fin 2) {z : HPlane} (hz : z ∈ slab T) :
    (A z (ex k) : ℂ) = heat z.1 (fun x => (X.a k x : ℂ)) z.2 := by
  have hT : 0 < T := (mem_slab.1 hz).1.trans (mem_slab.1 hz).2
  set Φ : HPlane → ℂ := fun w => (coulComp A k w : ℂ) with hΦ
  set Φ₀ : Plane → ℂ := fun x => (X.a k x : ℂ) with hΦ₀
  have hΦ₀m : MemLp Φ₀ 4 volume := (X.memLp_a k).ofReal
  have hΦc : ContinuousOn Φ (slab T) :=
    Complex.continuous_ofReal.comp_continuousOn (coul_smooth h k).continuousOn
  have heq : ∀ η : HPlane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ slab T →
      ∫ z in slab T, (-fderiv ℝ η z es - lap ex η z) • Φ z =
        ∫ z in slab T, η z • (0 : HPlane → ℂ) z := by
    intro η hη hηc hηS
    have h2 : ContDiffOn ℝ 2 (coulComp A k) (slab T) := contDiffOn_infty.1 (coul_smooth h k) 2
    have key := integral_mul_backwardHeat (isOpen_slab T) h2 hη hηc hηS
    have hz1 : ∀ z ∉ slab T, (-fderiv ℝ η z es - lap ex η z) = 0 := by
      intro z hz
      have : z ∉ tsupport fun z => -fderiv ℝ η z es - lap ex η z := fun hc =>
        hz (hηS (tsupport_backwardHeat_subset η hc))
      exact image_eq_zero_of_notMem_tsupport
        (f := fun z : HPlane => -fderiv ℝ η z es - lap ex η z) this
    have hrhs : ∫ z, (fderiv ℝ (coulComp A k) z es - lap ex (coulComp A k) z) * η z = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ slab T
      · simp only [coul_heat h hC k hz, zero_mul, Pi.zero_apply]
      · have : η z = 0 := image_eq_zero_of_notMem_tsupport fun hc => hz (hηS hc)
        simp only [this, mul_zero, Pi.zero_apply]
    rw [hrhs] at key
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hz1 z hz, zero_smul])]
    have e1 : (fun z => (-fderiv ℝ η z es - lap ex η z) • Φ z) = fun z =>
        ((coulComp A k z * (-fderiv ℝ η z es - lap ex η z) : ℝ) : ℂ) := by
      funext z
      rw [hΦ, Complex.real_smul]
      push_cast
      ring
    rw [e1, integral_complex_ofReal, key]
    simp
  have htr : HasTrace 1 Φ Φ₀ := by
    intro K hK
    refine (h.trace_a k K hK).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    have hm : AEStronglyMeasurable (fun x => A (s, x) (ex k) - X.a k x) (volume.restrict K) :=
      (continuous_slice_of_continuousOn_slab (coul_smooth h k).continuousOn
        hs).aestronglyMeasurable.sub (X.memLp_a k).aestronglyMeasurable.restrict
    refine eLpNorm_congr_norm_ae hm ?_ (Eventually.of_forall fun x => ?_)
    · have : (fun x => Φ (s, x) - Φ₀ x) = fun x => ((A (s, x) (ex k) - X.a k x : ℝ) : ℂ) := by
        funext x; simp [hΦ, hΦ₀, coulComp]
      rw [this]
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable hm
    · simp only [hΦ, hΦ₀, coulComp, ← Complex.ofReal_sub, Complex.norm_real]
  have hsol : IsHeatSolution T Φ₀ 0 Φ := by
    refine isHeatSolution_of_hasTrace (hΦ₀m.locallyIntegrable (by norm_num)) ?_
      (hΦc.locallyIntegrableOn (measurableSet_slab T)) heq htr
    intro T' _ K _
    exact integrableOn_zero
  set c : ℝ := 1 / (8 * T) with hc
  have hc0 : 0 < c := by positivity
  have hcT : 4 * c * T < 1 := by
    have : 4 * c * T = 1 / 2 := by
      rw [hc]; field_simp; norm_num
    rw [this]; norm_num
  have hexp : ∀ x : Plane, Real.exp (-c * ‖x‖ ^ 2) ^ (4 / 3 : ℝ) =
      Real.exp (-(4 / 3 * c) * ‖x‖ ^ 2) := fun x => by
    rw [← Real.exp_mul]; ring_nf
  have hg43 := integrable_gaussian_plane (c := 4 / 3 * c) (by positivity)
  have h0 : Integrable fun y : Plane => Real.exp (-c * ‖y‖ ^ 2) • Φ₀ y := by
    have h4 : Integrable fun y => ‖Φ₀ y‖ ^ 4 := by
      simpa using hΦ₀m.integrable_norm_pow (p := 4) (by norm_num)
    refine (hg43.add h4).mono' ((by fun_prop : Continuous fun y : Plane =>
      Real.exp (-c * ‖y‖ ^ 2)).aestronglyMeasurable.smul hΦ₀m.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply, ← hexp]
    exact coul_young (Real.exp_pos _).le (norm_nonneg _)
  have hgrowth : GaussGrowth T Φ := by
    obtain ⟨M, hM, hb⟩ := coul_L4 hT h k
    refine ⟨c, ?_⟩
    have hm : AEStronglyMeasurable Φ ((volume.restrict (Ioo 0 T)).prod volume) := by
      have := aestronglyMeasurable_of_continuousOn_slab hΦc
      rwa [volume_restrict_slab] at this
    have hgm : Measurable fun x : Plane => ENNReal.ofReal (Real.exp (-(4 / 3 * c) * ‖x‖ ^ 2)) :=
      (by fun_prop : Continuous fun x : Plane =>
        Real.exp (-(4 / 3 * c) * ‖x‖ ^ 2)).measurable.ennreal_ofReal
    have hFm : AEMeasurable (fun z : HPlane =>
        ENNReal.ofReal (Real.exp (-c * ‖z.2‖ ^ 2)) * ‖Φ z‖ₑ)
        ((volume.restrict (Ioo 0 T)).prod volume) :=
      ((by fun_prop : Continuous fun z : HPlane =>
        Real.exp (-c * ‖z.2‖ ^ 2)).measurable.ennreal_ofReal).aemeasurable.mul hm.eNorm
    rw [volume_restrict_slab, lintegral_prod _ hFm]
    set G : ℝ≥0∞ := ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-(4 / 3 * c) * ‖x‖ ^ 2)) with hG
    refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ => G + M ^ 4)
      fun s hs => ?_).trans_lt ?_
    · have hsl : Continuous fun x => A (s, x) (ex k) :=
        continuous_slice_of_continuousOn_slab (coul_smooth h k).continuousOn hs
      have h4 : ∫⁻ x, ‖A (s, x) (ex k)‖ₑ ^ 4 ≤ M ^ 4 := by
        have h5 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 4) (by norm_num)
          hsl.aestronglyMeasurable
        norm_num at h5
        rw [← h5]
        exact pow_le_pow_left' (hb s hs) 4
      refine (lintegral_mono (g := fun x : Plane =>
        ENNReal.ofReal (Real.exp (-(4 / 3 * c) * ‖x‖ ^ 2)) + ‖A (s, x) (ex k)‖ₑ ^ 4)
        fun x => ?_).trans ?_
      · change ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2)) * ‖((A (s, x) (ex k) : ℝ) : ℂ)‖ₑ ≤
          ENNReal.ofReal (Real.exp (-(4 / 3 * c) * ‖x‖ ^ 2)) + ‖A (s, x) (ex k)‖ₑ ^ 4
        rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real,
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (Real.exp_pos _).le (pow_nonneg (norm_nonneg _) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hexp]
        exact coul_young (Real.exp_pos _).le (norm_nonneg _)
      · rw [lintegral_add_left hgm]
        exact add_le_add le_rfl h4
    · rw [setLIntegral_const]
      refine ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨?_, ENNReal.pow_lt_top hM.lt_top⟩)
        measure_Ioo_lt_top
      exact hg43.lintegral_lt_top
  have hae := hsol.eq_heat_add_duhamel hT hcT h0
    (by simp only [Pi.zero_apply, smul_zero]; exact integrableOn_zero) hgrowth
  have hd0 : ∀ w : HPlane, duhamel (0 : HPlane → ℂ) w = 0 := fun w => by
    simp [duhamel, heat]
  simp only [hd0, add_zero] at hae
  have hcont : ContinuousOn (fun w : HPlane => heat w.1 Φ₀ w.2) (slab T) :=
    (contDiffOn_heat (heatAdm_of_memLp (by norm_num) hΦ₀m)).continuousOn.mono
      (prod_mono Ioo_subset_Ioi_self Subset.rfl)
  exact Measure.eqOn_open_of_ae_eq hae (isOpen_slab T) hΦc hcont hz

end Magnetic
