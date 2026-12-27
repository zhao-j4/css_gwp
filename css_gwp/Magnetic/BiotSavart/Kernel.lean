module

public import css_gwp.Magnetic.LinearDefs
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Newton and Biot–Savart kernels on `ℝ²`

Pointwise bounds, measurability and local integrability of `newtonKernel = (2π)⁻¹ log |x|` and of
`newtonGrad k = (2π)⁻¹ x_k / |x|²`, bounds for their integrals over balls which are explicit in the
position of the pole, and the two distributional identities: the field `(2π)⁻¹ x / |x|²` has
divergence `δ₀` and vanishing curl.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Real

public section

namespace Magnetic

/-! ### Pointwise bounds and measurability -/

/-- `|(2π)⁻¹ z_k / |z|²| ≤ (2π)⁻¹ |z|⁻¹`. -/
theorem abs_newtonGrad_le (k : Fin 2) (z : Plane) :
    |newtonGrad k z| ≤ (2 * π)⁻¹ * ‖z‖⁻¹ := by
  have h2 : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  rw [newtonGrad, abs_mul, abs_of_nonneg h2, abs_div, abs_of_nonneg (sq_nonneg ‖z‖)]
  refine mul_le_mul_of_nonneg_left ?_ h2
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hk : |z k| ≤ ‖z‖ := by
    have := PiLp.norm_apply_le z k
    rwa [Real.norm_eq_abs] at this
  rw [div_le_iff₀ (by positivity)]
  have h1 : ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hz'.ne', one_mul]
  rwa [h1]

/-- The Biot–Savart kernel is measurable. -/
theorem measurable_newtonGrad (k : Fin 2) : Measurable (newtonGrad k) := by
  unfold newtonGrad
  have : Measurable fun x : Plane => x k := (PiLp.continuous_apply 2 _ k).measurable
  exact (this.div (measurable_norm.pow_const 2)).const_mul _

/-- The Newton kernel is measurable. -/
theorem measurable_newtonKernel : Measurable newtonKernel := by
  unfold newtonKernel
  exact (Real.measurable_log.comp measurable_norm).const_mul _

/-! ### Integrability near the origin -/

private theorem finrank_plane : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin

private theorem integrable_radial {g : ℝ → ℝ}
    (hg : IntegrableOn (fun r => r * g r) (Ioc 0 1)) :
    Integrable fun z : Plane => (Iic (1 : ℝ)).indicator g ‖z‖ := by
  refine (integrable_fun_norm_addHaar (volume : Measure Plane)
    (f := (Iic (1 : ℝ)).indicator g)).2 ?_
  rw [finrank_plane]
  have h : IntegrableOn ((Iic (1 : ℝ)).indicator fun r => r * g r) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic]
    have : Iic (1 : ℝ) ∩ Ioi 0 = Ioc 0 1 := by rw [inter_comm, Ioi_inter_Iic]
    rwa [this]
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  by_cases hr : r ∈ Iic (1 : ℝ) <;> simp [hr]

/-- `|z|⁻¹` is integrable on the unit disc. -/
theorem integrable_indicator_inv_norm :
    Integrable fun z : Plane => (Iic (1 : ℝ)).indicator (fun r => r⁻¹) ‖z‖ := by
  refine integrable_radial ?_
  have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) := integrableOn_const (by simp)
  refine h.congr_fun (fun r hr => ?_) measurableSet_Ioc
  exact (mul_inv_cancel₀ hr.1.ne').symm

/-- `|log |z||` is integrable on the unit disc. -/
theorem integrable_indicator_log_norm :
    Integrable fun z : Plane => (Iic (1 : ℝ)).indicator (fun r => |Real.log r|) ‖z‖ := by
  refine integrable_radial ?_
  have h : IntegrableOn (fun r : ℝ => |r * Real.log r|) (Ioc 0 1) :=
    (Real.continuous_mul_log.abs.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  refine h.congr_fun (fun r hr => ?_) measurableSet_Ioc
  dsimp only
  rw [abs_mul, abs_of_pos hr.1]

private theorem inv_norm_le (z : Plane) :
    ‖z‖⁻¹ ≤ (Iic (1 : ℝ)).indicator (fun r => r⁻¹) ‖z‖ + 1 := by
  by_cases h : ‖z‖ ∈ Iic (1 : ℝ)
  · rw [indicator_of_mem h]
    linarith
  · rw [indicator_of_notMem h, zero_add]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

private theorem abs_log_norm_le {ρ : ℝ} (hρ : 0 ≤ ρ) {x : Plane} (hx : ‖x‖ ≤ ρ) (y : Plane) :
    |Real.log ‖x - y‖| ≤ (Iic (1 : ℝ)).indicator (fun r => |Real.log r|) ‖x - y‖
      + (Real.log (1 + ρ) + Real.log (1 + ‖y‖)) := by
  have h1 : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (1 + ‖y‖) := Real.log_nonneg (by linarith [norm_nonneg y])
  by_cases h : ‖x - y‖ ∈ Iic (1 : ℝ)
  · rw [indicator_of_mem h]
    linarith
  · have h' : 1 < ‖x - y‖ := not_le.1 h
    rw [indicator_of_notMem h, zero_add, abs_of_nonneg (Real.log_nonneg h'.le),
      ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by linarith) ?_
    have h3 := norm_sub_le x y
    nlinarith only [h3, hx, mul_nonneg hρ (norm_nonneg y)]

/-! ### Integrals over balls -/

/-- `∫_{|x| ≤ ρ} |newtonGrad k (x - y)| dx` is bounded uniformly in `y`. -/
theorem exists_integral_abs_newtonGrad_le (k : Fin 2) (ρ : ℝ) : ∃ C : ℝ, ∀ y : Plane,
    IntegrableOn (fun x => newtonGrad k (x - y)) (Metric.closedBall 0 ρ) ∧
      ∫ x in Metric.closedBall (0 : Plane) ρ, |newtonGrad k (x - y)| ≤ C := by
  set h : Plane → ℝ := fun z => (Iic (1 : ℝ)).indicator (fun r => r⁻¹) ‖z‖ with hh
  have hhint : Integrable h := integrable_indicator_inv_norm
  have hh0 : ∀ z, 0 ≤ h z := fun z =>
    indicator_apply_nonneg fun _ => inv_nonneg.2 (norm_nonneg z)
  set V := volume.real (Metric.closedBall (0 : Plane) ρ)
  have h2 : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  refine ⟨(2 * π)⁻¹ * ((∫ z, h z) + V), fun y => ?_⟩
  have hc : IntegrableOn (fun _ : Plane => (1 : ℝ)) (Metric.closedBall 0 ρ) :=
    integrableOn_const (measure_closedBall_lt_top (x := (0 : Plane))).ne
  have hb : IntegrableOn (fun x => (2 * π)⁻¹ * (h (x - y) + 1)) (Metric.closedBall 0 ρ) :=
    (((hhint.comp_sub_right y).integrableOn).add hc).const_mul _
  have hle : ∀ x, |newtonGrad k (x - y)| ≤ (2 * π)⁻¹ * (h (x - y) + 1) := fun x =>
    (abs_newtonGrad_le k (x - y)).trans (mul_le_mul_of_nonneg_left (inv_norm_le _) h2)
  have hint : IntegrableOn (fun x => newtonGrad k (x - y)) (Metric.closedBall 0 ρ) := by
    refine hb.mono' ((measurable_newtonGrad k).comp
      (measurable_id.sub_const y)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hle x
  refine ⟨hint, (integral_mono hint.abs hb hle).trans ?_⟩
  rw [integral_const_mul, integral_add (hhint.comp_sub_right y).integrableOn hc, setIntegral_const,
    smul_eq_mul, mul_one]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) h2
  rw [← integral_sub_right_eq_self h y]
  exact setIntegral_le_integral (hhint.comp_sub_right y) (Eventually.of_forall fun x => hh0 _)

/-- `∫_{|x| ≤ ρ} |newtonKernel (x - y)| dx ≤ C (1 + log (1 + |y|))`. -/
theorem exists_integral_abs_newtonKernel_le (ρ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Plane,
    IntegrableOn (fun x => newtonKernel (x - y)) (Metric.closedBall 0 ρ) ∧
      ∫ x in Metric.closedBall (0 : Plane) ρ, |newtonKernel (x - y)| ≤
        C * (1 + Real.log (1 + ‖y‖)) := by
  set h : Plane → ℝ := fun z => (Iic (1 : ℝ)).indicator (fun r => |Real.log r|) ‖z‖ with hh
  have hhint : Integrable h := integrable_indicator_log_norm
  have hh0 : ∀ z, 0 ≤ h z := fun z => indicator_apply_nonneg fun _ => abs_nonneg _
  set ρ' := max ρ 0 with hρ'
  have hρ0 : 0 ≤ ρ' := le_max_right _ _
  set V := volume.real (Metric.closedBall (0 : Plane) ρ)
  have hV : 0 ≤ V := measureReal_nonneg
  have hI : 0 ≤ ∫ z, h z := integral_nonneg hh0
  have hl : 0 ≤ Real.log (1 + ρ') := Real.log_nonneg (by linarith)
  have h2 : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  refine ⟨(2 * π)⁻¹ * ((∫ z, h z) + V * Real.log (1 + ρ') + V), ?_, fun y => ?_⟩
  · exact mul_nonneg h2 (add_nonneg (add_nonneg hI (mul_nonneg hV hl)) hV)
  set L := Real.log (1 + ‖y‖)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [norm_nonneg y])
  have hc : IntegrableOn (fun _ : Plane => Real.log (1 + ρ') + L) (Metric.closedBall 0 ρ) :=
    integrableOn_const (measure_closedBall_lt_top (x := (0 : Plane))).ne
  have hb : IntegrableOn (fun x => (2 * π)⁻¹ * (h (x - y) + (Real.log (1 + ρ') + L)))
      (Metric.closedBall 0 ρ) :=
    (((hhint.comp_sub_right y).integrableOn).add hc).const_mul _
  have hle : ∀ x ∈ Metric.closedBall (0 : Plane) ρ,
      |newtonKernel (x - y)| ≤ (2 * π)⁻¹ * (h (x - y) + (Real.log (1 + ρ') + L)) := by
    intro x hx
    rw [newtonKernel, abs_mul, abs_of_nonneg h2]
    refine mul_le_mul_of_nonneg_left (abs_log_norm_le hρ0 ?_ y) h2
    exact (mem_closedBall_zero_iff.1 hx).trans (le_max_left _ _)
  have hint : IntegrableOn (fun x => newtonKernel (x - y)) (Metric.closedBall 0 ρ) := by
    refine hb.mono' (measurable_newtonKernel.comp
      (measurable_id.sub_const y)).aestronglyMeasurable ?_
    refine (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun x hx => ?_
    rw [Real.norm_eq_abs]
    exact hle x hx
  refine ⟨hint, (setIntegral_mono_on hint.abs hb Metric.isClosed_closedBall.measurableSet
    hle).trans ?_⟩
  rw [integral_const_mul, integral_add (hhint.comp_sub_right y).integrableOn hc, setIntegral_const,
    smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h2
  have h1 : ∫ x in Metric.closedBall (0 : Plane) ρ, h (x - y) ≤ ∫ z, h z := by
    rw [← integral_sub_right_eq_self h y]
    exact setIntegral_le_integral (hhint.comp_sub_right y) (Eventually.of_forall fun x => hh0 _)
  change (∫ x in Metric.closedBall (0 : Plane) ρ, h (x - y)) + V * (Real.log (1 + ρ') + L) ≤ _
  have e1 := mul_nonneg hI hL
  have e2 := mul_nonneg (mul_nonneg hV hl) hL
  nlinarith only [h1, e1, e2, hV, hL]

private theorem locallyIntegrable_of_balls {g : Plane → ℝ}
    (h : ∀ ρ : ℝ, IntegrableOn g (Metric.closedBall 0 ρ)) : LocallyIntegrable g := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  exact (h ρ).mono_set hρ

/-- The Biot–Savart kernel is locally integrable. -/
theorem locallyIntegrable_newtonGrad (k : Fin 2) : LocallyIntegrable (newtonGrad k) := by
  refine locallyIntegrable_of_balls fun ρ => ?_
  obtain ⟨C, hC⟩ := exists_integral_abs_newtonGrad_le k ρ
  simpa using (hC 0).1

/-- The Newton kernel is locally integrable. -/
theorem locallyIntegrable_newtonKernel : LocallyIntegrable newtonKernel := by
  refine locallyIntegrable_of_balls fun ρ => ?_
  obtain ⟨C, _, hC⟩ := exists_integral_abs_newtonKernel_le ρ
  simpa using (hC 0).1

/-! ### Polar coordinates -/

/-- The unit vector of angle `θ`. -/
private noncomputable def ray (θ : ℝ) : Plane := Real.cos θ • e 0 + Real.sin θ • e 1

private theorem ray_apply_zero (θ : ℝ) : ray θ 0 = Real.cos θ := by simp [ray, e]

private theorem ray_apply_one (θ : ℝ) : ray θ 1 = Real.sin θ := by simp [ray, e]

private theorem norm_ray (θ : ℝ) : ‖ray θ‖ = 1 := by
  have : ‖ray θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ray_apply_zero, ray_apply_one,
      Real.cos_sq_add_sin_sq]
  exact (sq_eq_one_iff.1 this).resolve_right fun h => by linarith [norm_nonneg (ray θ)]

private theorem continuous_ray : Continuous ray := by
  unfold ray
  exact (Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)

private theorem integral_eq_polar (F : Plane → ℝ) :
    ∫ x, F x = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 * F (p.1 • ray p.2) := by
  have hmp : MeasurePreserving
      (fun q : ℝ × ℝ => WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm q)) volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hemb : MeasurableEmbedding
      (fun q : ℝ × ℝ => WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm q)) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.comp
      MeasurableEquiv.finTwoArrow.symm.measurableEmbedding
  rw [← hmp.integral_comp hemb F, ← integral_comp_polarCoord_symm, polarCoord_target]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
  rw [smul_eq_mul]
  congr 2
  ext i
  fin_cases i <;> simp [ray, e, MeasurableEquiv.finTwoArrow]

private theorem integrableOn_polar {H : ℝ × ℝ → ℝ} (hH : Continuous H) {R : ℝ}
    (h0 : ∀ p : ℝ × ℝ, R < p.1 → H p = 0) :
    IntegrableOn H (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
  have h1 : IntegrableOn H (Icc 0 R ×ˢ Icc (-π) π) :=
    hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  refine h0 p (lt_of_not_ge fun hle => hp.2 ?_)
  exact ⟨⟨(mem_Ioi.1 hp.1.1).le, hle⟩, Ioo_subset_Icc_self hp.1.2⟩

private theorem exists_fderiv_eq_zero {η : Plane → ℝ} (hc : HasCompactSupport η) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Plane, R < ‖x‖ → η x = 0 ∧ fderiv ℝ η x = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Plane)
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  have h : x ∉ tsupport η := fun h =>
    (mem_closedBall_zero_iff.1 (hR h)).not_gt ((le_max_left _ _).trans_lt hx)
  exact ⟨image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h⟩

private theorem fderiv_ray (η : Plane → ℝ) (x : Plane) (θ : ℝ) :
    fderiv ℝ η x (ray θ) =
      Real.cos θ * fderiv ℝ η x (e 0) + Real.sin θ * fderiv ℝ η x (e 1) := by
  simp [ray]

private theorem newtonGrad_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) (k : Fin 2) :
    r * newtonGrad k (r • ray θ) = (2 * π)⁻¹ * ray θ k := by
  rw [newtonGrad, norm_smul, Real.norm_of_nonneg hr.le, norm_ray, mul_one, PiLp.smul_apply,
    smul_eq_mul]
  field_simp

private theorem integral_div_zero {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) :
    ∫ x, (fderiv ℝ η x (e 0) * newtonGrad 0 x + fderiv ℝ η x (e 1) * newtonGrad 1 x) = -η 0 := by
  obtain ⟨R, hR0, hR⟩ := exists_fderiv_eq_zero hc
  set H : ℝ × ℝ → ℝ := fun p => (2 * π)⁻¹ * fderiv ℝ η (p.1 • ray p.2) (ray p.2) with hHdef
  have hfd : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have hray : Continuous fun p : ℝ × ℝ => ray p.2 := continuous_ray.comp continuous_snd
  have hH : Continuous H :=
    continuous_const.mul ((hfd.comp (continuous_fst.smul hray)).clm_apply hray)
  have hHint : IntegrableOn H (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    refine integrableOn_polar hH (R := R) fun p hp => ?_
    have : R < ‖p.1 • ray p.2‖ := by
      rw [norm_smul, norm_ray, mul_one]
      exact hp.trans_le (le_abs_self _)
    simp [hHdef, (hR _ this).2]
  rw [integral_eq_polar]
  have heq : EqOn (fun p : ℝ × ℝ => p.1 * (fderiv ℝ η (p.1 • ray p.2) (e 0)
      * newtonGrad 0 (p.1 • ray p.2) + fderiv ℝ η (p.1 • ray p.2) (e 1)
      * newtonGrad 1 (p.1 • ray p.2))) H (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    intro p hp
    have h0 := newtonGrad_polar (mem_Ioi.1 hp.1) p.2 0
    have h1 := newtonGrad_polar (mem_Ioi.1 hp.1) p.2 1
    rw [ray_apply_zero] at h0
    rw [ray_apply_one] at h1
    simp only [hHdef]
    rw [fderiv_ray]
    linear_combination fderiv ℝ η (p.1 • ray p.2) (e 0) * h0
      + fderiv ℝ η (p.1 • ray p.2) (e 1) * h1
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) heq,
    Measure.volume_eq_prod, ← setIntegral_prod_swap,
    setIntegral_prod (fun z : ℝ × ℝ => H z.swap) (by
      rw [Measure.volume_eq_prod] at hHint
      exact hHint.swap)]
  simp only [Prod.swap_prod_mk]
  have hinner : ∀ θ : ℝ, ∫ r in Ioi (0 : ℝ), H (r, θ) = -((2 * π)⁻¹ * η 0) := by
    intro θ
    have hd : ∀ r : ℝ, HasDerivAt (fun r => (2 * π)⁻¹ * η (r • ray θ)) (H (r, θ)) r := by
      intro r
      have h1 : HasDerivAt (fun r : ℝ => r • ray θ) (ray θ) r := by
        simpa using (hasDerivAt_id r).smul_const (ray θ)
      exact ((hη.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h1).const_mul _
    have hint : IntegrableOn (fun r => H (r, θ)) (Ioi 0) := by
      have h1 : IntegrableOn (fun r => H (r, θ)) (Icc 0 R) :=
        (hH.comp (Continuous.prodMk_left θ)).integrableOn_Icc
      refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => ?_
      have hr' : R < r := lt_of_not_ge fun hle => hr.2 ⟨(mem_Ioi.1 hr.1).le, hle⟩
      have : R < ‖r • ray θ‖ := by
        rw [norm_smul, norm_ray, mul_one]
        exact hr'.trans_le (le_abs_self _)
      simp [hHdef, (hR _ this).2]
    have htop : Tendsto (fun r : ℝ => (2 * π)⁻¹ * η (r • ray θ)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop R] with r hr
      have : R < ‖r • ray θ‖ := by
        rw [norm_smul, norm_ray, mul_one]
        exact hr.trans_le (le_abs_self _)
      rw [(hR _ this).1, mul_zero]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hd r) hint htop]
    simp
  simp only [hinner]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
  have := Real.pi_ne_zero
  field_simp
  ring

private theorem integral_curl_zero {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) :
    ∫ x, (fderiv ℝ η x (e 0) * newtonGrad 1 x - fderiv ℝ η x (e 1) * newtonGrad 0 x) = 0 := by
  obtain ⟨R, hR0, hR⟩ := exists_fderiv_eq_zero hc
  set H : ℝ × ℝ → ℝ := fun p => (2 * π)⁻¹ * (Real.sin p.2 * fderiv ℝ η (p.1 • ray p.2) (e 0)
    - Real.cos p.2 * fderiv ℝ η (p.1 • ray p.2) (e 1)) with hHdef
  have hfd : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have hray : Continuous fun p : ℝ × ℝ => ray p.2 := continuous_ray.comp continuous_snd
  have hfr : Continuous fun p : ℝ × ℝ => fderiv ℝ η (p.1 • ray p.2) :=
    hfd.comp (continuous_fst.smul hray)
  have hH : Continuous H :=
    continuous_const.mul (((Real.continuous_sin.comp continuous_snd).mul
      (hfr.clm_apply continuous_const)).sub ((Real.continuous_cos.comp continuous_snd).mul
      (hfr.clm_apply continuous_const)))
  have hHint : IntegrableOn H (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    refine integrableOn_polar hH (R := R) fun p hp => ?_
    have : R < ‖p.1 • ray p.2‖ := by
      rw [norm_smul, norm_ray, mul_one]
      exact hp.trans_le (le_abs_self _)
    simp [hHdef, (hR _ this).2]
  rw [integral_eq_polar]
  have heq : EqOn (fun p : ℝ × ℝ => p.1 * (fderiv ℝ η (p.1 • ray p.2) (e 0)
      * newtonGrad 1 (p.1 • ray p.2) - fderiv ℝ η (p.1 • ray p.2) (e 1)
      * newtonGrad 0 (p.1 • ray p.2))) H (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    intro p hp
    have h0 := newtonGrad_polar (mem_Ioi.1 hp.1) p.2 0
    have h1 := newtonGrad_polar (mem_Ioi.1 hp.1) p.2 1
    rw [ray_apply_zero] at h0
    rw [ray_apply_one] at h1
    simp only [hHdef]
    linear_combination fderiv ℝ η (p.1 • ray p.2) (e 0) * h1
      - fderiv ℝ η (p.1 • ray p.2) (e 1) * h0
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) heq,
    Measure.volume_eq_prod, setIntegral_prod H (by rwa [Measure.volume_eq_prod] at hHint)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ => -((2 * π)⁻¹ * r⁻¹) * η (r • ray θ)) (H (r, θ)) θ := by
    intro θ
    have h1 : HasDerivAt ray (-Real.sin θ • e 0 + Real.cos θ • e 1) θ :=
      ((Real.hasDerivAt_cos θ).smul_const (e 0)).add ((Real.hasDerivAt_sin θ).smul_const (e 1))
    have h2 := ((hη.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      (h1.const_smul r)).const_mul (-((2 * π)⁻¹ * r⁻¹))
    refine h2.congr_deriv ?_
    simp only [hHdef, Pi.smul_apply, map_smul, map_add, smul_eq_mul]
    field_simp
    ring
  have hint : IntervalIntegrable (fun θ => H (r, θ)) volume (-π) π :=
    (hH.comp (Continuous.prodMk_right r)).intervalIntegrable _ _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos]), intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hd θ) hint]
  have h : ray π = ray (-π) := by simp [ray]
  rw [h, sub_self]

/-! ### The distributional identities -/

private theorem hasCompactSupport_add_right {η : Plane → ℝ} (hc : HasCompactSupport η)
    (y : Plane) : HasCompactSupport fun x => η (x + y) :=
  hc.comp_homeomorph (Homeomorph.addRight y)

/-- The field `(2π)⁻¹ (x - y)/|x - y|²` has divergence `δ_y`. -/
theorem integral_fderiv_mul_newtonGrad {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (y : Plane) :
    ∫ x, (fderiv ℝ η x (e 0) * newtonGrad 0 (x - y) + fderiv ℝ η x (e 1) * newtonGrad 1 (x - y)) =
      -η y := by
  have h := integral_div_zero (η := fun x => η (x + y))
    (hη.comp (contDiff_id.add contDiff_const)) (hasCompactSupport_add_right hc y)
  simp only [fderiv_comp_add_right, zero_add] at h
  rw [← h, ← integral_add_right_eq_self _ y]
  simp only [add_sub_cancel_right]

/-- The field `(2π)⁻¹ (x - y)/|x - y|²` is curl free. -/
theorem integral_fderiv_mul_newtonGrad_curl {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (y : Plane) :
    ∫ x, (fderiv ℝ η x (e 0) * newtonGrad 1 (x - y) - fderiv ℝ η x (e 1) * newtonGrad 0 (x - y)) =
      0 := by
  have h := integral_curl_zero (η := fun x => η (x + y))
    (hη.comp (contDiff_id.add contDiff_const)) (hasCompactSupport_add_right hc y)
  simp only [fderiv_comp_add_right] at h
  rw [← h, ← integral_add_right_eq_self _ y]
  simp only [add_sub_cancel_right]

end Magnetic
