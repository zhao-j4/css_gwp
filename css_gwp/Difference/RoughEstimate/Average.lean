module

public import css_gwp.Magnetic.Analysis.WeakDeriv.Mollify
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Averages at scale `t` in the plane

For a fixed smooth probability kernel `ρ` supported in the unit ball, `avg t h x = ∫ ρ(z) h(x+tz)`.
We prove `‖avg t h - h‖₂ ≤ t ‖∇h‖₂`, `‖∇ avg t h‖₂ ≤ ‖∇h‖₂` and the logarithmic bound
`‖avg ε h‖_∞ ≤ C (‖h‖₂ + √(1 + log(2/ε)) ‖∇h‖₂)`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic.RoughC

/-- The averaging kernel. -/
def rho : Plane → ℝ := mollifier 0

/-- The kernel is smooth. -/
lemma rho_contDiff : ContDiff ℝ ∞ rho := contDiff_mollifier 0

/-- The kernel is continuous. -/
lemma rho_continuous : Continuous rho := rho_contDiff.continuous

/-- The kernel has compact support. -/
lemma rho_compact : HasCompactSupport rho := hasCompactSupport_mollifier 0

/-- The kernel is nonnegative. -/
lemma rho_nonneg (z : Plane) : 0 ≤ rho z := mollifier_nonneg 0 z

/-- The kernel has integral one. -/
lemma rho_integral : ∫ z, rho z = 1 := integral_mollifier 0

/-- The kernel is integrable. -/
lemma rho_integrable : Integrable rho := rho_continuous.integrable_of_hasCompactSupport rho_compact

/-- The kernel vanishes outside the unit ball. -/
lemma rho_eq_zero {z : Plane} (hz : 1 ≤ ‖z‖) : rho z = 0 := by
  by_contra h
  have h1 : z ∈ Function.support (mollifier 0 : Plane → ℝ) := h
  rw [support_mollifier, mem_ball_zero_iff] at h1
  have h2 : (mollifierBump Plane 0).rOut ≤ 1 := by
    simp only [mollifierBump]
    norm_num
  linarith

/-- The kernel is bounded. -/
lemma exists_rho_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, rho z ≤ M := by
  obtain ⟨M, hM⟩ := rho_continuous.bounded_above_of_compact_support rho_compact
  exact ⟨max M 0, le_max_right _ _, fun z =>
    (le_abs_self _).trans ((hM z).trans (le_max_left _ _))⟩

/-- The probability measure `ρ(z) dz`. -/
def rhoMeas : Measure Plane := volume.withDensity fun z => ENNReal.ofReal (rho z)

/-- `ρ(z) dz` is a probability measure. -/
instance : IsProbabilityMeasure rhoMeas := by
  constructor
  rw [rhoMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal rho_integrable (Eventually.of_forall rho_nonneg),
    rho_integral, ENNReal.ofReal_one]

/-- Lower integrals against `ρ(z) dz`. -/
lemma lintegral_rhoMeas (F : Plane → ℝ≥0∞) :
    ∫⁻ z, F z ∂rhoMeas = ∫⁻ z, ENNReal.ofReal (rho z) * F z := by
  rw [rhoMeas, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    rho_continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

/-- The average of `h` at scale `t`. -/
def avg (t : ℝ) (h : Plane → ℂ) (x : Plane) : ℂ := ∫ z, rho z • h (x + t • z)

/-- The norm of `ρ(z) w`. -/
lemma enorm_rho_smul (z : Plane) (w : ℂ) : ‖rho z • w‖ₑ = ENNReal.ofReal (rho z) * ‖w‖ₑ := by
  rw [eNorm_smul, Real.eNorm_eq_ofReal (rho_nonneg z)]

/-- `ρ f` is integrable for continuous `f`. -/
lemma integrable_rho_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F}
    (hf : Continuous f) : Integrable fun z => rho z • f z :=
  (rho_continuous.smul hf).integrable_of_hasCompactSupport rho_compact.smul_right

/-- Jensen's inequality for a probability measure and the square. -/
lemma sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) : (∫⁻ a, f a ∂μ) ^ 2 ≤ ∫⁻ a, f a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have h2 := pow_le_pow_left' h 2
  refine h2.trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The square of the `L²` norm. -/
lemma eLpNorm_two_sq {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : AEStronglyMeasurable f volume) : eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := f) (p := 2) two_ne_zero hf
  simpa using h

/-- `L²` bound for a function dominated by a probability average of translates of `G`. -/
lemma eLpNorm_le_of_le_average {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {F : Type*} [NormedAddCommGroup F] {u : Plane → F}
    (hu : AEStronglyMeasurable u volume) {G : Plane → ℝ≥0∞} (hG : Measurable G) {τ : α → Plane}
    (hτ : Measurable τ) (c : ℝ≥0∞) (hc : c ≠ ⊤) (h : ∀ x, ‖u x‖ₑ ≤ c * ∫⁻ a, G (x + τ a) ∂μ) :
    eLpNorm u 2 volume ^ 2 ≤ c ^ 2 * ∫⁻ y, G y ^ 2 := by
  have hm : Measurable fun p : Plane × α => G (p.1 + τ p.2) :=
    hG.comp (measurable_fst.add (hτ.comp measurable_snd))
  rw [eLpNorm_two_sq hu]
  calc ∫⁻ x, ‖u x‖ₑ ^ 2 ≤ ∫⁻ x, c ^ 2 * ∫⁻ a, G (x + τ a) ^ 2 ∂μ := by
        refine lintegral_mono fun x => ?_
        refine (pow_le_pow_left' (h x) 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_right (sq_lintegral_le μ
          (hm.comp measurable_prodMk_left).aemeasurable) _
    _ = c ^ 2 * ∫⁻ x, ∫⁻ a, G (x + τ a) ^ 2 ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)
    _ = c ^ 2 * ∫⁻ a, ∫⁻ x, G (x + τ a) ^ 2 ∂volume ∂μ := by
        rw [lintegral_lintegral_swap (hm.pow_const 2).aemeasurable]
    _ = c ^ 2 * ∫⁻ y, G y ^ 2 := by
        simp only [lintegral_add_right_eq_self (μ := (volume : Measure Plane))
          (fun y => G y ^ 2), lintegral_const, measure_univ, mul_one]

variable {h : Plane → ℂ}

/-- The derivative of the average. -/
lemma hasFDerivAt_avg (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (t : ℝ) (x : Plane) :
    HasFDerivAt (avg t h) (∫ z, rho z • fderiv ℝ h (x + t • z)) x := by
  have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hd.bounded_above_of_compact_support (hc.fderiv ℝ)
  have hcont : ∀ y : Plane, Continuous fun z : Plane => y + t • z := fun y => by fun_prop
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun z => rho z * M)
    (F := fun y z => rho z • h (y + t • z))
    (F' := fun y z => rho z • fderiv ℝ h (y + t • z)) (s := univ) univ_mem
    (Eventually.of_forall fun y =>
      (integrable_rho_smul (hh.continuous.comp (hcont y))).aestronglyMeasurable)
    (integrable_rho_smul (hh.continuous.comp (hcont x)))
    (integrable_rho_smul (hd.comp (hcont x))).aestronglyMeasurable
    (Eventually.of_forall fun z y _ => ?_) (rho_integrable.mul_const M)
    (Eventually.of_forall fun z y _ => ?_)
  · rw [norm_smul, Real.norm_of_nonneg (rho_nonneg z)]
    exact mul_le_mul_of_nonneg_left (hM _) (rho_nonneg z)
  · exact ((hh.differentiable one_ne_zero (y + t • z)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (t • z))).const_smul (rho z)

/-- The average of a `C¹` compactly supported function is `C¹`. -/
lemma contDiff_avg (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (t : ℝ) :
    ContDiff ℝ 1 (avg t h) := by
  have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hd.bounded_above_of_compact_support (hc.fderiv ℝ)
  refine contDiff_one_iff_fderiv.2 ⟨fun x => (hasFDerivAt_avg hh hc t x).differentiableAt, ?_⟩
  have e : fderiv ℝ (avg t h) = fun x => ∫ z, rho z • fderiv ℝ h (x + t • z) :=
    funext fun x => (hasFDerivAt_avg hh hc t x).fderiv
  rw [e]
  refine continuous_of_dominated (bound := fun z => rho z * M)
    (fun x => (integrable_rho_smul (hd.comp (by fun_prop))).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun z => ?_) (rho_integrable.mul_const M)
    (Eventually.of_forall fun z => by fun_prop)
  rw [norm_smul, Real.norm_of_nonneg (rho_nonneg z)]
  exact mul_le_mul_of_nonneg_left (hM _) (rho_nonneg z)

/-- The average of a compactly supported function has compact support. -/
lemma hasCompactSupport_avg (hc : HasCompactSupport h) (t : ℝ) : HasCompactSupport (avg t h) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (R + |t|)) fun x hx => ?_
  have h0 : ∀ z, rho z • h (x + t • z) = 0 := fun z => by
    by_cases hz : 1 ≤ ‖z‖
    · rw [rho_eq_zero hz, zero_smul]
    have : h (x + t • z) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hm => hx ?_
      have h1 := mem_closedBall_zero_iff.1 (hR hm)
      have h2 : ‖t • z‖ ≤ |t| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg t) (not_le.1 hz).le
      have h3 := norm_sub_le (x + t • z) (t • z)
      rw [add_sub_cancel_right] at h3
      exact mem_closedBall_zero_iff.2 (by linarith)
    rw [this, smul_zero]
  rw [avg, integral_congr_ae (Eventually.of_forall h0), integral_zero]

/-- `‖∇ avg t h‖₂ ≤ ‖∇h‖₂`. -/
lemma eLpNorm_fderiv_avg_le (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (t : ℝ) :
    eLpNorm (fderiv ℝ (avg t h)) 2 volume ≤ eLpNorm (fderiv ℝ h) 2 volume := by
  have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hm := ((contDiff_avg hh hc t).continuous_fderiv one_ne_zero).aestronglyMeasurable
    (μ := (volume : Measure Plane))
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [eLpNorm_two_sq hd.aestronglyMeasurable]
  have := eLpNorm_le_of_le_average rhoMeas hm (G := fun y => ‖fderiv ℝ h y‖ₑ)
    hd.eNorm.measurable (τ := fun z => t • z) (measurable_const_smul t) 1 ENNReal.one_ne_top
    (fun x => ?_)
  · simpa using this
  rw [(hasFDerivAt_avg hh hc t x).fderiv, one_mul, lintegral_rhoMeas]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
  rw [eNorm_smul, Real.eNorm_eq_ofReal (rho_nonneg z)]

/-- `‖avg t h - h‖₂ ≤ t ‖∇h‖₂`. -/
lemma eLpNorm_avg_sub_le (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun x => h x - avg t h x) 2 volume ≤
      ENNReal.ofReal t * eLpNorm (fderiv ℝ h) 2 volume := by
  have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  set ν : Measure ℝ := volume.restrict (Ioc 0 1) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  have hm : AEStronglyMeasurable (fun x => h x - avg t h x) volume :=
    (hh.continuous.sub (contDiff_avg hh hc t).continuous).aestronglyMeasurable
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, eLpNorm_two_sq hd.aestronglyMeasurable]
  refine eLpNorm_le_of_le_average (rhoMeas.prod ν) hm (G := fun y => ‖fderiv ℝ h y‖ₑ)
    hd.eNorm.measurable (τ := fun a => (a.2 * t) • a.1) (by fun_prop) _ ENNReal.ofReal_ne_top
    fun x => ?_
  have hpt : ∀ z, ‖rho z • (h (x + t • z) - h x)‖ₑ ≤ ENNReal.ofReal (rho z) *
      (ENNReal.ofReal t * ∫⁻ s, ‖fderiv ℝ h (x + (s * t) • z)‖ₑ ∂ν) := fun z => by
    rw [enorm_rho_smul]
    by_cases hz : 1 ≤ ‖z‖
    · simp [rho_eq_zero hz]
    refine mul_le_mul_right ?_ _
    have hder : ∀ s : ℝ, HasDerivAt (fun s => h (x + (s * t) • z))
        (fderiv ℝ h (x + (s * t) • z) (t • z)) s := fun s => by
      have h1 : HasDerivAt (fun s : ℝ => x + (s * t) • z) (t • z) s := by
        simpa using (((hasDerivAt_id s).mul_const t).smul_const z).const_add x
      exact (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1
    have hcont : Continuous fun s : ℝ => fderiv ℝ h (x + (s * t) • z) (t • z) :=
      (hd.comp (by fun_prop)).clm_apply continuous_const
    have e : h (x + t • z) - h x = ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ h (x + (s * t) • z) (t • z) := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
          (hcont.intervalIntegrable _ _)]
      simp
    rw [e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ht]
    refine ENNReal.ofReal_le_ofReal (((fderiv ℝ h _).le_opNorm _).trans ?_)
    rw [mul_comm, norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht (not_le.1 hz).le) (norm_nonneg _)
  have e : h x - avg t h x = -∫ z, rho z • (h (x + t • z) - h x) := by
    have h1 : Integrable fun z => rho z • h (x + t • z) :=
      integrable_rho_smul (hh.continuous.comp (by fun_prop))
    have h2 : Integrable fun z => rho z • h x := rho_integrable.smul_const _
    simp only [smul_sub]
    rw [integral_sub h1 h2, integral_smul_const, rho_integral, one_smul, neg_sub, avg]
  have hmeas : Measurable fun a : Plane × ℝ => ‖fderiv ℝ h (x + (a.2 * t) • a.1)‖ₑ :=
    (hd.comp (by fun_prop)).eNorm.measurable
  rw [e, eNorm_neg, lintegral_prod _ hmeas.aemeasurable, lintegral_rhoMeas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
  refine (hpt z).trans_eq ?_
  ring

/-! ### The logarithmic bound -/

/-- `∫_{ε < |y| ≤ R} |y|⁻² = 2π log(R/ε)`. -/
lemma lintegral_annulus {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ∫⁻ y : Plane, ENNReal.ofReal ((Ioc ε R).indicator (fun r => (r ^ 2)⁻¹) ‖y‖) =
      ENNReal.ofReal (2 * Real.pi * Real.log (R / ε)) := by
  set f : ℝ → ℝ := (Ioc ε R).indicator (fun r => (r ^ 2)⁻¹) with hf
  have hR : 0 < R := hε.trans_le hεR
  have h0 : ∀ r, 0 ≤ f r := fun r => indicator_nonneg (fun r _ => by positivity) r
  have hval : ∫ y : Plane, f ‖y‖ = 2 * Real.pi * Real.log (R / ε) := by
    rw [integral_fun_norm_addHaar (volume : Measure Plane) f]
    have e : ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ Plane - 1) • f r = Real.log (R / ε) := by
      have h1 : ∀ r : ℝ, r ^ (Module.finrank ℝ Plane - 1) • f r =
          (Ioc ε R).indicator (fun r => r⁻¹) r := fun r => by
        rw [finrank_euclideanSpace_fin, hf]
        by_cases hr : r ∈ Ioc ε R
        · have : r ≠ 0 := (hε.trans hr.1).ne'
          rw [indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul, show 2 - 1 = 1 from rfl,
            pow_one]
          field_simp
        · rw [indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]
      simp only [h1]
      rw [setIntegral_indicator measurableSet_Ioc,
        show Ioi (0 : ℝ) ∩ Ioc ε R = Ioc ε R from
          inter_eq_right.2 fun r hr => hε.trans hr.1,
        ← intervalIntegral.integral_of_le hεR, integral_inv_of_pos hε hR]
    have hb : (volume : Measure Plane).real (ball 0 1) = Real.pi := by
      rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
      simp [Real.pi_pos.le]
    rw [e, hb, finrank_euclideanSpace_fin]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring
  have hlog : 0 ≤ Real.log (R / ε) := Real.log_nonneg ((one_le_div hε).2 hεR)
  have hint : Integrable fun y : Plane => f ‖y‖ := by
    have hm : Measurable fun y : Plane => f ‖y‖ :=
      ((measurable_id.pow_const 2).inv.indicator measurableSet_Ioc).comp measurable_norm
    have hdom : Integrable ((closedBall (0 : Plane) R).indicator fun _ => (ε ^ 2)⁻¹) :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (h0 _)]
    by_cases hy : ‖y‖ ∈ Ioc ε R
    · rw [hf, indicator_of_mem hy, indicator_of_mem (mem_closedBall_zero_iff.2 hy.2)]
      exact inv_anti₀ (pow_pos hε 2) (pow_le_pow_left₀ hε.le hy.1.le 2)
    · rw [hf, indicator_of_notMem hy]
      exact indicator_nonneg (fun _ _ => by positivity) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => h0 _), hval]

/-- The radial weight `Φ(y) = ∫_ε^2 t⁻³ ρ(y/t) dt`. -/
def radWeight (ε : ℝ) (y : Plane) : ℝ≥0∞ :=
  ∫⁻ t in Ioc ε 2, ENNReal.ofReal ((t ^ 3)⁻¹ * rho (t⁻¹ • y))

/-- The integrand of the radial weight is measurable. -/
lemma measurable_radIntegrand :
    Measurable fun p : ℝ × Plane => ENNReal.ofReal ((p.1 ^ 3)⁻¹ * rho (p.1⁻¹ • p.2)) :=
  (((measurable_fst.pow_const 3).inv).mul
    (rho_continuous.measurable.comp (measurable_fst.inv.smul measurable_snd))).ennreal_ofReal

/-- The radial weight is measurable. -/
lemma measurable_radWeight (ε : ℝ) : Measurable (radWeight ε) :=
  measurable_radIntegrand.lintegral_prod_left'

/-- `∫_m^∞ t⁻³ dt = 1/(2m²)`. -/
lemma lintegral_inv_cube {m : ℝ} (hm : 0 < m) :
    ∫⁻ t in Ioi m, ENNReal.ofReal ((t ^ 3)⁻¹) = ENNReal.ofReal ((2 * m ^ 2)⁻¹) := by
  have hrp : ∀ t ∈ Ioi m, t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := fun t ht => by
    rw [Real.rpow_neg (hm.trans ht).le]
    norm_num
  have hint : IntegrableOn (fun t : ℝ => (t ^ 3)⁻¹) (Ioi m) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hm).congr_fun hrp measurableSet_Ioi
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi m)] fun t : ℝ => (t ^ 3)⁻¹ :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
      have : 0 < t := hm.trans ht
      simp only [Pi.zero_apply]
      positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint h0]
  congr 1
  rw [← setIntegral_congr_fun measurableSet_Ioi hrp,
    integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hm,
    show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg hm.le, Real.rpow_two]
  field_simp

/-- The square of `|y| Φ(y)` is bounded by a multiple of `max(ε, |y|)⁻²` on `|y| ≤ 2`. -/
lemma radWeight_le {M ε : ℝ} (hM : 0 ≤ M) (hρ : ∀ z, rho z ≤ M) (hε : 0 < ε) (y : Plane) :
    ‖y‖ₑ * radWeight ε y ≤
      if ‖y‖ ≤ 2 then ENNReal.ofReal (M / (2 * max ε ‖y‖)) else 0 := by
  have hz : ∀ t ∈ Ioc ε 2, t ≤ ‖y‖ → rho (t⁻¹ • y) = 0 := fun t ht hty => by
    have ht0 : 0 < t := hε.trans ht.1
    refine rho_eq_zero ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, ← div_eq_inv_mul, one_le_div ht0]
    exact hty
  split_ifs with h2
  · set m := max ε ‖y‖ with hm
    have hm0 : 0 < m := lt_of_lt_of_le hε (le_max_left _ _)
    have h1 : radWeight ε y ≤ ENNReal.ofReal M * ENNReal.ofReal ((2 * m ^ 2)⁻¹) := by
      rw [← lintegral_inv_cube hm0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, radWeight,
        ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_mono fun t => ?_
      by_cases ht : t ∈ Ioc ε 2
      swap
      · simp [indicator_of_notMem ht]
      rw [indicator_of_mem ht]
      by_cases hty : t ≤ ‖y‖
      · simp [hz t ht hty]
      have htm : m ≤ t := max_le ht.1.le (not_le.1 hty).le
      rcases htm.eq_or_lt with htm' | htm'
      · have htε : ε < m := htm' ▸ ht.1
        have : m = ‖y‖ := (max_choice ε ‖y‖).resolve_left (fun hc => by
          rw [← hm] at hc; exact htε.ne' hc)
        exact absurd (htm'.symm.le.trans this.le) hty
      have ht0 : 0 < t := hε.trans ht.1
      rw [indicator_of_mem (mem_Ioi.2 htm'), ← ENNReal.ofReal_mul hM, mul_comm M]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hρ _) (by positivity))
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hM,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy : ‖y‖ ≤ m := le_max_right _ _
    calc ‖y‖ * (M * (2 * m ^ 2)⁻¹) ≤ m * (M * (2 * m ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hy (by positivity)
      _ = M / (2 * m) := by field_simp
  · have : radWeight ε y = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioc fun t ht => ?_
      simp [hz t ht (ht.2.trans (not_le.1 h2).le)]
    rw [this, mul_zero]

/-- The square integral of `|y| Φ(y)` grows logarithmically in `1/ε`. -/
lemma lintegral_radWeight_sq_le {M ε : ℝ} (hM : 0 ≤ M) (hρ : ∀ z, rho z ≤ M) (hε : 0 < ε)
    (hε2 : ε ≤ 2) : ∫⁻ y, (‖y‖ₑ * radWeight ε y) ^ 2 ≤
      ENNReal.ofReal (M ^ 2 / 4 * (Real.pi + 2 * Real.pi * Real.log (2 / ε))) := by
  have hlog : 0 ≤ Real.log (2 / ε) := Real.log_nonneg ((one_le_div hε).2 hε2)
  set a : Plane → ℝ≥0∞ := (closedBall (0 : Plane) ε).indicator
    (fun _ => ENNReal.ofReal ((ε ^ 2)⁻¹)) with ha
  set b : Plane → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((Ioc ε 2).indicator (fun r => (r ^ 2)⁻¹) ‖y‖)
    with hb
  have hpt : ∀ y, (‖y‖ₑ * radWeight ε y) ^ 2 ≤ ENNReal.ofReal (M ^ 2 / 4) * (a y + b y) := by
    intro y
    refine (pow_le_pow_left' (radWeight_le hM hρ hε y) 2).trans ?_
    split_ifs with h2
    swap
    · simp
    have hm0 : 0 < max ε ‖y‖ := lt_of_lt_of_le hε (le_max_left _ _)
    have h1 : ENNReal.ofReal ((max ε ‖y‖ ^ 2)⁻¹) ≤ a y + b y := by
      by_cases hy : ‖y‖ ≤ ε
      · rw [max_eq_left hy, ha, indicator_of_mem (mem_closedBall_zero_iff.2 hy)]
        exact le_self_add
      · have hy' : ε < ‖y‖ := not_le.1 hy
        rw [max_eq_right hy'.le]
        refine le_trans ?_ le_add_self
        simp only [hb]
        have hmem : ‖y‖ ∈ Ioc ε 2 := ⟨hy', h2⟩
        rw [indicator_of_mem hmem]
    refine le_trans ?_ (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))
  have hA : ∫⁻ y, a y = ENNReal.ofReal Real.pi := by
    rw [ha, lintegral_indicator_const measurableSet_closedBall,
      EuclideanSpace.volume_closedBall_fin_two,
      ← ENNReal.ofReal_pow hε.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have ham : Measurable a := measurable_const.indicator measurableSet_closedBall
  calc ∫⁻ y, (‖y‖ₑ * radWeight ε y) ^ 2
      ≤ ∫⁻ y, ENNReal.ofReal (M ^ 2 / 4) * (a y + b y) := lintegral_mono hpt
    _ = ENNReal.ofReal (M ^ 2 / 4) *
        (ENNReal.ofReal Real.pi + ENNReal.ofReal (2 * Real.pi * Real.log (2 / ε))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left ham, hA]
        simp only [hb]
        rw [lintegral_annulus hε hε2]
    _ = _ := by
        rw [← ENNReal.ofReal_add Real.pi_pos.le (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

end Magnetic.RoughC
