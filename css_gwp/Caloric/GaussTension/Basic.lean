module

public import css_gwp.Caloric.ScalarData
public import css_gwp.Caloric.Equations
public import css_gwp.Magnetic.ParabolicBochner
public import css_gwp.Magnetic.HeatEquation
public import css_gwp.Magnetic.Heat.HeatBounds
public import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Caloric.MetricEquivalence.Coulomb

/-!
# The Gauss tension field along a caloric solution

`G` solves `(∂_s - Δ) G = |𝐃φ|²` in the sense of distributions up to `s = 0`, with data `Ḡ`, and
satisfies Tychonoff's growth condition. These are the inputs of the Duhamel representation.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

variable {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}

/-- The forcing `|𝐃φ|²` of the heat equation for `G`, as a complex function. -/
@[expose] noncomputable def gaussSource (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ)
    (w : HPlane) : ℂ :=
  ((∑ j, ‖covD A (ex j) φ w‖ ^ 2 : ℝ) : ℂ)

/-- `G` as a complex function. -/
@[expose] noncomputable def gaussC (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ)
    (w : HPlane) : ℂ :=
  (gaussField A φ w : ℂ)

/-- `𝐃_j φ` is smooth on the slab. -/
theorem contDiffOn_covD_flow (h : IsCaloricFlow S X A φ) (j : Fin 2) :
    ContDiffOn ℝ ∞ (covD A (ex j) φ) (slab S) :=
  contDiffOn_covD (isOpen_slab S) h.ym.smooth h.smooth (ex j)

/-- `|𝐃φ|²` is smooth on the slab. -/
theorem contDiffOn_gaussSource (h : IsCaloricFlow S X A φ) :
    ContDiffOn ℝ ∞ (gaussSource A φ) (slab S) := by
  have h1 : ContDiffOn ℝ ∞ (fun w => ∑ j, ‖covD A (ex j) φ w‖ ^ 2) (slab S) :=
    ContDiffOn.sum fun j _ => (contDiffOn_covD_flow h j).norm_sq ℝ
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn h1

/-- `G` is smooth on the slab. -/
theorem contDiffOn_gaussField (h : IsCaloricFlow S X A φ) :
    ContDiffOn ℝ ∞ (gaussField A φ) (slab S) := by
  have h1 : ContDiffOn ℝ ∞ (fun z => (1 - ‖φ z‖ ^ 2) / 2) (slab S) :=
    (contDiffOn_const.sub (h.smooth.norm_sq ℝ)).div_const _
  exact h1.sub (contDiffOn_magField (isOpen_slab S) h.ym.smooth)

/-- `G`, viewed as complex valued, is smooth on the slab. -/
theorem contDiffOn_gaussC (h : IsCaloricFlow S X A φ) :
    ContDiffOn ℝ ∞ (gaussC A φ) (slab S) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_gaussField h)

/-- The scalar field of a finite-energy configuration is measurable. -/
theorem FEConfig.aestronglyMeasurable_φ (X : FEConfig) : AEStronglyMeasurable X.φ volume := by
  have := (X.weak_Dφ 0).2.1.aestronglyMeasurable
  rwa [Measure.restrict_univ] at this

/-- `‖𝐃φ‖₂ < ∞`. -/
theorem FEConfig.dNorm_ne_top (X : FEConfig) : (∑ j, eLpNorm (X.Dφ j) 2 volume) ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun j _ => (X.memLp_Dφ j).eLpNorm_ne_top

/-- `G ∈ L^∞`. -/
theorem FEConfig.memLp_G_top (X : FEConfig) : MemLp X.G ⊤ volume := X.memLp_G

/-- `F₁₂ ∈ L²`. -/
theorem FEConfig.memLp_F_two (X : FEConfig) : MemLp X.F 2 volume :=
  (X.memLp_da 0 1).sub (X.memLp_da 1 0)

/-- `‖|𝐃φ|²‖ = Σ_j ‖𝐃_j φ‖²`, pointwise. -/
theorem enorm_gaussSource_eq_sum_sq (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (z : HPlane) :
    ‖gaussSource A φ z‖ₑ = ∑ j, ‖covD A (ex j) φ z‖ₑ ^ 2 := by
  rw [gaussSource, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `∫ |𝐃φ(s)|² dx ≤ 2 M²` if `‖𝐃_j φ(s)‖₂ ≤ M`. -/
theorem lintegral_enorm_gaussSource_slice_le (h : IsCaloricFlow S X A φ) {M : ℝ≥0∞} {s : ℝ}
    (hs : s ∈ Ioo 0 S) (hb : ∀ j, eLpNorm (fun x => covD A (ex j) φ (s, x)) 2 volume ≤ M) :
    ∫⁻ x, ‖gaussSource A φ (s, x)‖ₑ ≤ 2 * M ^ 2 := by
  have hcj : ∀ j : Fin 2, Continuous fun x => covD A (ex j) φ (s, x) := fun j =>
    continuous_slice_of_continuousOn_slab (contDiffOn_covD_flow h j).continuousOn hs
  simp only [enorm_gaussSource_eq_sum_sq]
  rw [lintegral_finsetSum _ fun j _ => ((hcj j).eNorm.measurable.pow_const 2)]
  refine (Finset.sum_le_sum (g := fun _ => M ^ 2) fun j _ => ?_).trans (by simp)
  rw [← eLpNorm_two_sq (hcj j).aestronglyMeasurable]
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).2 (hb j)

/-- The forcing `|𝐃φ|²` is integrable on the slab. -/
theorem integrableOn_gaussSource (h : IsCaloricFlow S X A φ) :
    IntegrableOn (gaussSource A φ) (slab S) := by
  have hc := (contDiffOn_gaussSource h).continuousOn
  refine ⟨aestronglyMeasurable_of_continuousOn_slab hc, ?_⟩
  obtain ⟨M, hM, hb⟩ := h.bound_Dφ
  have hm : AEStronglyMeasurable (gaussSource A φ)
      (volume.restrict (slab S) : Measure HPlane) := aestronglyMeasurable_of_continuousOn_slab hc
  change ∫⁻ z, ‖gaussSource A φ z‖ₑ ∂(volume.restrict (slab S)) < ⊤
  rw [volume_restrict_slab] at hm ⊢
  rw [lintegral_prod _ hm.eNorm]
  have key : ∀ s ∈ Ioo 0 S, ∫⁻ x, ‖gaussSource A φ (s, x)‖ₑ ≤ 2 * M ^ 2 := fun s hs =>
    lintegral_enorm_gaussSource_slice_le h hs fun j => hb s hs j
  refine (setLIntegral_mono' measurableSet_Ioo key).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp)
    (ENNReal.pow_lt_top hM.lt_top)) measure_Ioo_lt_top

/-- The integrated-by-parts form of `(∂_s - Δ) G = |𝐃φ|²`. -/
theorem integral_gaussC_backwardHeat (h : IsCaloricFlow S X A φ) {η : HPlane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ slab S) :
    ∫ z in slab S, (-fderiv ℝ η z es - lap ex η z) • gaussC A φ z =
      ∫ z in slab S, η z • gaussSource A φ z := by
  have h2 : ContDiffOn ℝ 2 (gaussField A φ) (slab S) := by
    exact_mod_cast contDiffOn_infty.1 (contDiffOn_gaussField h) 2
  have key := integral_mul_backwardHeat (isOpen_slab S) h2 hη hηc hηS
  have hz1 : ∀ z ∉ slab S, (-fderiv ℝ η z es - lap ex η z) = 0 := by
    intro z hz
    have : z ∉ tsupport fun z => -fderiv ℝ η z es - lap ex η z := fun hc =>
      hz (hηS (tsupport_backwardHeat_subset η hc))
    exact image_eq_zero_of_notMem_tsupport
      (f := fun z : HPlane => -fderiv ℝ η z es - lap ex η z) this
  have hz2 : ∀ z ∉ slab S, η z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hc => hz (hηS hc)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hz1 z hz, zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hz2 z hz, zero_smul])]
  have e1 : (fun z => (-fderiv ℝ η z es - lap ex η z) • gaussC A φ z) = fun z =>
      ((gaussField A φ z * (-fderiv ℝ η z es - lap ex η z) : ℝ) : ℂ) := by
    funext z
    rw [gaussC, Complex.real_smul]
    push_cast
    ring
  have e2 : (fun z => η z • gaussSource A φ z) = fun z =>
      (((∑ j, ‖covD A (ex j) φ z‖ ^ 2) * η z : ℝ) : ℂ) := by
    funext z
    rw [gaussSource, Complex.real_smul]
    push_cast
    ring
  rw [e1, e2, integral_complex_ofReal, integral_complex_ofReal, key]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ slab S
  · simp only [heat_gaussField h.ym h.smooth h.eq hz]
  · simp only [hz2 z hz, mul_zero]

/-- `G(s) → Ḡ` in `L¹_loc`. -/
theorem hasTrace_gaussC (h : IsCaloricFlow S X A φ) (hS : 0 < S) :
    HasTrace 1 (gaussC A φ) (fun x => (X.G x : ℂ)) := by
  intro K hK
  set μ := volume.restrict K with hμ
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hφs : ∀ t ∈ Ioo 0 S, Continuous fun x => φ (t, x) := fun t ht =>
    continuous_slice_of_continuousOn_slab h.smooth.continuousOn ht
  set d : ℝ → ℝ≥0∞ := fun s => eLpNorm (fun x => φ (s, x) - X.φ x) 2 μ with hd
  have hd0 : Tendsto d (𝓝[>] 0) (𝓝 0) := h.trace_φ K hK
  set e : ℝ → ℝ≥0∞ := fun s => eLpNorm (fun x => magField A (s, x) - X.F x) 2 μ with he
  have he0 : Tendsto e (𝓝[>] 0) (𝓝 0) := h.mag.trace K hK
  have hXm : AEStronglyMeasurable X.φ μ := X.aestronglyMeasurable_φ.restrict
  set b := eLpNorm X.φ 2 μ with hb
  have hbt : b ≠ ⊤ := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), d s < 1 := hd0.eventually_lt_const zero_lt_one
    obtain ⟨s, hs1, hs⟩ := (h1.and (Ioo_mem_nhdsGT hS)).exists
    have h2 : X.φ = (fun x => φ (s, x)) - fun x => φ (s, x) - X.φ x := by
      funext x; simp
    have h3 : MemLp (fun x => φ (s, x)) 2 μ := memLp_restrict_of_continuous (hφs s hs) hK
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨h3.eLpNorm_ne_top, (hs1.trans ENNReal.one_lt_top).ne⟩) ?_
    rw [hb]
    conv_lhs => rw [h2]
    exact eLpNorm_sub_le one_le_two
  set V : ℝ≥0∞ := (μ univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hV
  have hVt : V ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hlim : Tendsto (fun s => d s * (d s + 2 * b) + e s * V) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s => d s * (d s + 2 * b)) (𝓝[>] 0) (𝓝 (0 * (0 + 2 * b))) :=
      ENNReal.Tendsto.mul hd0 (Or.inr (by
        rw [zero_add]; exact ENNReal.mul_ne_top (by simp) hbt))
        (hd0.add_const _) (Or.inr (by simp))
    have h2 : Tendsto (fun s => e s * V) (𝓝[>] 0) (𝓝 (0 * V)) :=
      ENNReal.Tendsto.mul_const he0 (Or.inr hVt)
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  set f1 : Plane → ℝ := fun x => ‖φ (s, x) - X.φ x‖ with hf1
  set f2 : Plane → ℝ := fun x => ‖φ (s, x) - X.φ x‖ + 2 * ‖X.φ x‖ with hf2
  have hm1 : AEStronglyMeasurable f1 μ :=
    ((hφs s hs).aestronglyMeasurable.sub hXm).norm
  have hm2 : AEStronglyMeasurable f2 μ := hm1.add (hXm.norm.const_mul 2)
  have hFm : AEStronglyMeasurable (fun x => magField A (s, x) - X.F x) μ :=
    (continuous_slice_of_continuousOn_slab
      (contDiffOn_magField (isOpen_slab S) h.ym.smooth).continuousOn hs).aestronglyMeasurable.sub
      X.memLp_F_two.aestronglyMeasurable.restrict
  have hpt : ∀ x, ‖gaussC A φ (s, x) - (X.G x : ℂ)‖ ≤
      ‖f1 x * f2 x + ‖magField A (s, x) - X.F x‖‖ := by
    intro x
    have h0 : 0 ≤ f1 x * f2 x := mul_nonneg (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _)))
    rw [Real.norm_of_nonneg (add_nonneg h0 (norm_nonneg _)), gaussC, ← Complex.ofReal_sub,
      Complex.norm_real]
    have h1 : gaussField A φ (s, x) - X.G x =
        (‖X.φ x‖ ^ 2 - ‖φ (s, x)‖ ^ 2) / 2 - (magField A (s, x) - X.F x) := by
      simp only [gaussField, FEConfig.G, gaussTension]; ring
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    have h2 := abs_norm_sub_norm_le (φ (s, x)) (X.φ x)
    have h3 := norm_le_norm_add_norm_sub' (φ (s, x)) (X.φ x)
    rw [Real.norm_eq_abs, abs_div, abs_two, abs_sub_comm, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg (φ (s, x))) (norm_nonneg (X.φ x)))]
    have h4 : (‖φ (s, x)‖ + ‖X.φ x‖) ≤ f2 x := by
      simp only [hf2]; linarith
    have h5 : |‖φ (s, x)‖ - ‖X.φ x‖| ≤ f1 x := h2
    have h6 := mul_le_mul h4 h5 (abs_nonneg _) (h4.trans' (by positivity))
    nlinarith only [h6, h0]
  have hn1 : eLpNorm f1 2 μ = d s := eLpNorm_norm _ ((hφs s hs).aestronglyMeasurable.sub hXm)
  have hn2 : eLpNorm f2 2 μ ≤ d s + 2 * b := by
    refine (eLpNorm_add_le (f := f1) (g := fun x => 2 * ‖X.φ x‖) one_le_two).trans ?_
    refine add_le_add hn1.le (le_of_eq ?_)
    have h1 : (fun x => 2 * ‖X.φ x‖) = (2 : ℝ) • fun x => ‖X.φ x‖ := rfl
    rw [h1, eLpNorm_const_smul, eLpNorm_norm _ hXm, ← ofReal_norm]
    simp [hb]
  calc eLpNorm (fun x => gaussC A φ (s, x) - (X.G x : ℂ)) 1 μ
      ≤ eLpNorm (fun x => f1 x * f2 x + ‖magField A (s, x) - X.F x‖) 1 μ := by
        refine eLpNorm_mono_ae ?_ (Eventually.of_forall hpt)
        exact (continuous_slice_of_continuousOn_slab
          (contDiffOn_gaussC h).continuousOn hs).aestronglyMeasurable.sub
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            X.memLp_G_top.aestronglyMeasurable.restrict)
    _ ≤ eLpNorm (fun x => f1 x * f2 x) 1 μ +
          eLpNorm (fun x => ‖magField A (s, x) - X.F x‖) 1 μ :=
        eLpNorm_add_le le_rfl
    _ ≤ d s * (d s + 2 * b) + e s * V := by
        refine add_le_add ?_ ?_
        · have h1 : eLpNorm (f1 • f2) 1 μ ≤ eLpNorm f1 2 μ * eLpNorm f2 2 μ :=
            eLpNorm_smul_le_mul_eLpNorm hm1 hm2
          exact h1.trans (mul_le_mul' hn1.le hn2)
        · rw [eLpNorm_norm _ hFm]
          exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hFm

private theorem gaussW_weight_memLp : MemLp (fun x : Plane => Real.exp (-1 * ‖x‖ ^ 2)) 2 volume := by
  have h1 : Integrable (fun x : Plane => Real.exp (-2 * ‖x‖ ^ 2)) := by
    have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Plane) (b := 2) (by simp) 0 0
    refine this.norm.congr (Eventually.of_forall fun x => ?_)
    change ‖Complex.exp _‖ = _
    rw [Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  have hm : AEStronglyMeasurable (fun x : Plane => Real.exp (-1 * ‖x‖ ^ 2)) volume :=
    (by fun_prop : Continuous fun x : Plane => Real.exp (-1 * ‖x‖ ^ 2)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 (h1.congr (Eventually.of_forall fun x => ?_))
  change _ = Real.exp _ ^ 2
  simp only [sq, ← Real.exp_add]
  ring_nf

/-- `G` satisfies Tychonoff's growth condition. -/
theorem gaussGrowth_gaussC (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) :
    GaussGrowth S (gaussC A φ) := by
  obtain ⟨C, hC⟩ := IsCaloricFlow.eLpNorm_sub_data_le
  refine ⟨1, ?_⟩
  set w : Plane → ℝ := fun x => Real.exp (-1 * ‖x‖ ^ 2) with hw
  set q : Plane → ℝ := fun x => 1 - ‖X.φ x‖ ^ 2 with hq
  have hwc : Continuous w := by rw [hw]; fun_prop
  have hwi : Integrable w := integrable_gaussian_plane one_pos
  have hw1 : ∀ x, w x ≤ 1 := fun x => Real.exp_le_one_iff.2 (by nlinarith only [sq_nonneg ‖x‖])
  have hw0 : ∀ x, 0 ≤ w x := fun x => (Real.exp_pos _).le
  have hwq : Integrable fun x => w x * (3 / 2 + |q x|) := by
    have h1 : Integrable (w * fun x => |q x|) :=
      gaussW_weight_memLp.integrable_mul (q := 2) (p := 2) X.memLp_charge.abs
    refine ((hwi.mul_const (3 / 2)).add h1).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  set μ := (volume.restrict (Ioo 0 S)).prod (volume : Measure Plane) with hμ
  have hsnd : ∀ {g : Plane → ℝ≥0∞}, AEMeasurable g volume →
      ∫⁻ z : HPlane, g z.2 ∂μ = volume (Ioo 0 S) * ∫⁻ x, g x := by
    intro g hg
    rw [hμ, lintegral_prod _ hg.comp_snd]
    change ∫⁻ _ in Ioo 0 S, ∫⁻ x, g x = _
    rw [setLIntegral_const, mul_comm]
  have hFm : MemLp (magField A) 2 μ := by
    have := h.mag.memLp
    rwa [volume_restrict_slab] at this
  have hwF : ∫⁻ z : HPlane, ENNReal.ofReal (w z.2) * ‖magField A z‖ₑ ∂μ < ⊤ := by
    have h1 : MemLp (fun z : HPlane => w z.2) 2 μ := by
      refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
      have h2 := gaussW_weight_memLp.eLpNorm_lt_top
      have h3 : eLpNorm (fun z : HPlane => w z.2) 2 μ ^ 2 =
          volume (Ioo 0 S) * eLpNorm w 2 volume ^ 2 := by
        rw [eLpNorm_two_sq (f := fun z : HPlane => w z.2) (μ := μ)
          (hwc.comp continuous_snd).aestronglyMeasurable,
          eLpNorm_two_sq hwc.aestronglyMeasurable]
        exact hsnd (g := fun x => ‖w x‖ₑ ^ 2) (hwc.eNorm.measurable.pow_const 2).aemeasurable
      have h4 : eLpNorm (fun z : HPlane => w z.2) 2 μ ^ 2 < ⊤ := by
        rw [h3]
        exact ENNReal.mul_lt_top measure_Ioo_lt_top (ENNReal.pow_lt_top h2)
      exact (ENNReal.pow_lt_top_iff.1 h4).resolve_right two_ne_zero
    have h5 : Integrable ((fun z : HPlane => w z.2) * magField A) μ :=
      h1.integrable_mul (q := 2) (p := 2) hFm
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h5.2
    rw [Pi.mul_apply, eNorm_mul, Real.eNorm_of_nonneg (hw0 _)]
  set B : ℝ≥0∞ := C * ENNReal.ofReal (S ^ (1 / 2 : ℝ)) * ∑ j, eLpNorm (X.Dφ j) 2 volume with hB
  have hBt : B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) X.dNorm_ne_top
  have hdm : AEMeasurable (fun z : HPlane => ‖φ z - X.φ z.2‖ₑ ^ 2) μ := by
    have h1 : AEStronglyMeasurable φ μ := by
      have := aestronglyMeasurable_of_continuousOn_slab h.smooth.continuousOn
      rwa [volume_restrict_slab] at this
    exact (h1.sub X.aestronglyMeasurable_φ.comp_snd).eNorm.pow_const 2
  have hdd : ∫⁻ z : HPlane, ‖φ z - X.φ z.2‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [hμ, lintegral_prod _ hdm]
    refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ => B ^ 2) fun s hs => ?_).trans_lt ?_
    · have hm : AEStronglyMeasurable (fun x => φ (s, x) - X.φ x) volume :=
        (continuous_slice_of_continuousOn_slab h.smooth.continuousOn
          hs).aestronglyMeasurable.sub X.aestronglyMeasurable_φ
      change ∫⁻ x, ‖φ (s, x) - X.φ x‖ₑ ^ 2 ≤ B ^ 2
      rw [← eLpNorm_two_sq hm]
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).2 ((hC S X A φ hS h hF s hs).trans ?_)
      rw [hB]
      gcongr
      exacts [hs.1.le, hs.2.le]
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hBt.lt_top) measure_Ioo_lt_top
  have hpt : ∀ z : HPlane, ENNReal.ofReal (w z.2) * ‖gaussC A φ z‖ₑ ≤
      ENNReal.ofReal (w z.2 * (3 / 2 + |q z.2|)) + ‖φ z - X.φ z.2‖ₑ ^ 2 +
        ENNReal.ofReal (w z.2) * ‖magField A z‖ₑ := by
    intro z
    have h0 : ‖gaussC A φ z‖ ≤ (3 / 2 + |q z.2|) + ‖φ z - X.φ z.2‖ ^ 2 + ‖magField A z‖ := by
      rw [gaussC, Complex.norm_real, gaussField, gaussTension]
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      have h1 := norm_le_norm_add_norm_sub' (φ z) (X.φ z.2)
      have h2 : ‖X.φ z.2‖ ^ 2 ≤ 1 + |q z.2| := by
        have := neg_abs_le (q z.2)
        simp only [hq] at this ⊢
        linarith
      have h3 : ‖φ z‖ ^ 2 ≤ 2 * ‖X.φ z.2‖ ^ 2 + 2 * ‖φ z - X.φ z.2‖ ^ 2 := by
        nlinarith only [h1, norm_nonneg (φ z), sq_nonneg (‖X.φ z.2‖ - ‖φ z - X.φ z.2‖)]
      rw [Real.norm_eq_abs, abs_le]
      have h4 := sq_nonneg ‖φ z‖
      have h5 := abs_nonneg (q z.2)
      have h6 := sq_nonneg ‖φ z - X.φ z.2‖
      constructor <;> linarith only [h2, h3, h4, h5, h6]
    have h7 : w z.2 * ‖gaussC A φ z‖ ≤ w z.2 * (3 / 2 + |q z.2|) + ‖φ z - X.φ z.2‖ ^ 2 +
        w z.2 * ‖magField A z‖ := by
      refine (mul_le_mul_of_nonneg_left h0 (hw0 _)).trans ?_
      rw [mul_add, mul_add]
      gcongr
      exact mul_le_of_le_one_left (sq_nonneg _) (hw1 _)
    have hn1 : 0 ≤ w z.2 * (3 / 2 + |q z.2|) := mul_nonneg (hw0 _) (by positivity)
    have hn2 : 0 ≤ w z.2 * ‖magField A z‖ := mul_nonneg (hw0 _) (norm_nonneg _)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (hw0 _)]
    refine (ENNReal.ofReal_le_ofReal h7).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (add_nonneg hn1 (sq_nonneg _)) hn2,
      ENNReal.ofReal_add hn1 (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_mul (hw0 z.2), ENNReal.ofReal_mul (hw0 z.2), ofReal_norm (magField A z)]
  rw [volume_restrict_slab, ← hμ]
  refine (lintegral_mono hpt).trans_lt ?_
  have m1 : AEMeasurable (fun z : HPlane => ENNReal.ofReal (w z.2 * (3 / 2 + |q z.2|))) μ :=
    (hwq.aestronglyMeasurable.aemeasurable.ennreal_ofReal).comp_snd
  have m2 : AEMeasurable (fun z : HPlane => ENNReal.ofReal (w z.2 * (3 / 2 + |q z.2|)) +
      ‖φ z - X.φ z.2‖ₑ ^ 2) μ := m1.add hdm
  rw [lintegral_add_left' m2, lintegral_add_left' m1]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, hdd⟩, hwF⟩
  rw [hsnd (g := fun x => ENNReal.ofReal (w x * (3 / 2 + |q x|)))
    hwq.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  refine ENNReal.mul_lt_top measure_Ioo_lt_top ?_
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hwq.2
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

end Magnetic
