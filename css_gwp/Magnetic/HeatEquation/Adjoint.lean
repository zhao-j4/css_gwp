module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.Heat.HeatKernel
import css_gwp.Magnetic.ParabolicBochner
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The heat kernel as fundamental solution of the adjoint heat equation

* `integrable_heatKernel_mul_backwardHeat`, `integral_heatKernel_mul_backwardHeat`:
  `∫_{τ>0} ∫ G_τ(x - y) (-∂_s - Δ)η(t + τ, x) dx dτ = η(t, y)` for test functions `η`.
* `exists_lintegral_heatKernel_le_gauss`: Gaussian decay of the heat flow of a bounded set.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

/-- The heat kernel is integrable on finite strips of heat-time × space. -/
theorem integrableOn_heatKernel_strip (T : ℝ) (y : Plane) :
    IntegrableOn (fun w : HPlane => heatKernel w.1 (w.2 - y)) (Ioc 0 T ×ˢ univ) := by
  have hm : Measurable fun w : HPlane => heatKernel w.1 (w.2 - y) :=
    measurable_heatKernel_uncurry.comp (measurable_fst.prodMk (measurable_snd.sub_const y))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact (integrable_heatKernel hτ.1).comp_sub_right y
  · refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have h : ∀ x : Plane, ‖heatKernel τ (x - y)‖ = heatKernel τ (x - y) := fun x =>
      Real.norm_of_nonneg (heatKernel_nonneg hτ.1.le _)
    simp only [h]
    rw [integral_sub_right_eq_self (heatKernel τ) y, integral_heatKernel hτ.1]

/-- A function continuous on positive times, times a test function, is integrable on `τ > δ`. -/
private lemma integrableOn_mul_of_continuousOn {u κ : HPlane → ℝ}
    (hu : ContinuousOn u (Ioi 0 ×ˢ univ)) (hκ : Continuous κ) (hc : HasCompactSupport κ)
    {δ : ℝ} (hδ : 0 < δ) : IntegrableOn (fun w => u w * κ w) (Ioi δ ×ˢ univ) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have h1 : IntegrableOn (fun w => u w * κ w) (Icc δ R ×ˢ Metric.closedBall 0 R) :=
    ((hu.mono (show Icc δ R ×ˢ Metric.closedBall (0 : Plane) R ⊆ Ioi 0 ×ˢ univ from
      fun w hw => ⟨hδ.trans_le hw.1.1, mem_univ _⟩)).mul hκ.continuousOn).integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod MeasurableSet.univ) fun w hw => ?_
  have h2 : w ∉ tsupport κ := fun h => by
    have h3 := hR h
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at h3
    exact hw.2 ⟨⟨(mem_Ioi.1 hw.1.1).le, (le_abs_self _).trans h3.1⟩,
      mem_closedBall_zero_iff.2 h3.2⟩
  rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]

private lemma integrableOn_heatKernel_mul {κ : HPlane → ℝ} (hκ : Continuous κ)
    (hc : HasCompactSupport κ) (y : Plane) :
    IntegrableOn (fun w : HPlane => heatKernel w.1 (w.2 - y) * κ w) (Ioi 0 ×ˢ univ) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hκ.bounded_above_of_compact_support hc
  have h1 : IntegrableOn (fun w : HPlane => heatKernel w.1 (w.2 - y) * κ w) (Ioc 0 R ×ˢ univ) :=
    (integrableOn_heatKernel_strip R y).mul_bdd hκ.aestronglyMeasurable (ae_of_all _ hB)
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod MeasurableSet.univ) fun w hw => ?_
  have h2 : w ∉ tsupport κ := fun h => by
    have h3 := hR h
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at h3
    exact hw.2 ⟨⟨hw.1.1, (le_abs_self _).trans h3.1⟩, mem_univ _⟩
  rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]

/-- **The integrand of the adjoint representation is integrable.** -/
theorem integrable_heatKernel_mul_backwardHeat {η : HPlane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (t : ℝ) (y : Plane) :
    IntegrableOn (fun w : HPlane => heatKernel w.1 (w.2 - y) *
      (-fderiv ℝ η (t + w.1, w.2) es - lap ex η (t + w.1, w.2))) (Ioi 0 ×ˢ univ) := by
  set g : HPlane → ℝ := fun z => -fderiv ℝ η z es - lap ex η z with hg
  have hgc : HasCompactSupport g :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_backwardHeat_subset η)
  have h := integrableOn_heatKernel_mul (κ := fun w => g (w + (t, 0)))
    ((continuous_backwardHeat hη).comp (continuous_id.add continuous_const))
    (hgc.comp_homeomorph (Homeomorph.addRight ((t, 0) : HPlane))) y
  refine h.congr_fun (fun w _ => ?_) (measurableSet_Ioi.prod MeasurableSet.univ)
  have e1 : w + ((t, 0) : HPlane) = (t + w.1, w.2) := Prod.ext (add_comm _ _) (add_zero _)
  simp only [e1, hg]

private lemma fderiv_slice {f : HPlane → ℝ} {τ : ℝ} {x : Plane} (hf : DifferentiableAt ℝ f (τ, x))
    (v : Plane) : fderiv ℝ (fun x => f (τ, x)) x v = fderiv ℝ f (τ, x) (0, v) := by
  have h : HasFDerivAt (fun x => f (τ, x))
      ((fderiv ℝ f (τ, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right τ x)
  rw [h.fderiv]
  rfl

private lemma integral_heatKernel_mul_lap {φ : HPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {τ : ℝ} (hτ : 0 < τ) (y : Plane) :
    ∫ x, heatKernel τ (x - y) * lap ex φ (τ, x) =
      ∫ x, kern (kernDt 1) τ (x - y) * φ (τ, x) := by
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.1 hφ 2
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
  set ψ : Plane → ℝ := fun x => φ (τ, x) with hψ
  have hψ2 : ContDiff ℝ 2 ψ := hφ2.comp (contDiff_prodMk_right τ)
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (hc.isCompact.image continuous_snd) fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport (f := φ) fun h => hx ⟨(τ, x), h, rfl⟩
  set u : Plane → ℝ := fun x => heatKernel τ (x - y) with hu
  have hu2 : ContDiff ℝ 2 u := by
    have h : ContDiff ℝ 2 (heatKernel τ) := by
      exact_mod_cast contDiff_infty.1 (contDiff_heatKernel τ) 2
    exact h.comp (contDiff_id.sub contDiff_const)
  have hlap : ∀ x, lap ex φ (τ, x) =
      ∑ j, fderiv ℝ (fun w => fderiv ℝ ψ w (e j)) x (e j) := by
    intro x
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (fun w => fderiv ℝ ψ w (e j)) =
        fun w => (fun z => fderiv ℝ φ z (ex j)) (τ, w) :=
      funext fun w => fderiv_slice (hφ2.differentiable two_ne_zero _) _
    rw [h1]
    exact (fderiv_slice ((((hφ2.fderiv_right h2.ge).clm_apply contDiff_const).differentiable
      one_ne_zero) _) _).symm
  have hdu : ∀ x, ∑ j, fderiv ℝ (fun w => fderiv ℝ u w (e j)) x (e j) =
      kern (kernDt 1) τ (x - y) := by
    intro x
    have h1 := deriv_heatKernel hτ (x - y)
    have h3 : (fun s => heatKernel s (x - y)) = fun s => kern 1 s (x - y) :=
      funext fun s => (kern_one _ _).symm
    rw [h3, (hasDerivAt_kern_time 1 hτ (x - y)).deriv] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4 : (fun w => fderiv ℝ u w (e j)) =
        fun w => (fun z => fderiv ℝ (heatKernel τ) z (e j)) (w - y) :=
      funext fun w => by simp only [hu, fderiv_comp_sub]
    rw [h4]
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (e j))
      (fderiv_comp_sub (𝕜 := ℝ) (f := fun z => fderiv ℝ (heatKernel τ) z (e j)) (x := x) y)
  have hψ' : ∀ j, ContDiff ℝ 1 fun w => fderiv ℝ ψ w (e j) := fun j =>
    (hψ2.fderiv_right h2.ge).clm_apply contDiff_const
  have hu' : ∀ j, ContDiff ℝ 1 fun w => fderiv ℝ u w (e j) := fun j =>
    (hu2.fderiv_right h2.ge).clm_apply contDiff_const
  have hi1 : ∀ j, Integrable fun x => u x * fderiv ℝ (fun w => fderiv ℝ ψ w (e j)) x (e j) :=
    fun j => (hu2.continuous.mul (((hψ' j).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (((hψc.fderiv_apply ℝ (e j)).fderiv_apply ℝ (e j)).mul_left)
  have hi2 : ∀ j, Integrable fun x => fderiv ℝ (fun w => fderiv ℝ u w (e j)) x (e j) * ψ x :=
    fun j => ((((hu' j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hψ2.continuous).integrable_of_hasCompactSupport hψc.mul_left
  calc ∫ x, heatKernel τ (x - y) * lap ex φ (τ, x)
      = ∫ x, ∑ j, u x * fderiv ℝ (fun w => fderiv ℝ ψ w (e j)) x (e j) := by
        simp only [hlap, Finset.mul_sum, hu]
    _ = ∑ j, ∫ x, u x * fderiv ℝ (fun w => fderiv ℝ ψ w (e j)) x (e j) :=
        integral_finsetSum _ fun j _ => hi1 j
    _ = ∑ j, ∫ x, fderiv ℝ (fun w => fderiv ℝ u w (e j)) x (e j) * ψ x :=
        Finset.sum_congr rfl fun j _ =>
          integral_mul_fderiv_fderiv_of_tsupport_subset isOpen_univ hu2.contDiffOn hψ2 hψc
            (subset_univ _) (e j)
    _ = ∫ x, ∑ j, fderiv ℝ (fun w => fderiv ℝ u w (e j)) x (e j) * ψ x :=
        (integral_finsetSum _ fun j _ => hi2 j).symm
    _ = _ := by simp only [← Finset.sum_mul, hdu, hψ]

private lemma setIntegral_prod_univ {f : HPlane → ℝ} {I : Set ℝ}
    (hf : IntegrableOn f (I ×ˢ univ)) :
    ∫ w in I ×ˢ univ, f w = ∫ τ in I, ∫ x, f (τ, x) := by
  rw [Measure.volume_eq_prod] at hf ⊢
  rw [setIntegral_prod f hf]
  simp only [Measure.restrict_univ]

private lemma integrable_prod_of_integrableOn {f : HPlane → ℝ} {I : Set ℝ}
    (hf : IntegrableOn f (I ×ˢ univ)) :
    Integrable f ((volume.restrict I).prod (volume : Measure Plane)) := by
  rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ] at hf

private lemma continuousOn_comp_sub (g : ℝ → Plane → ℝ)
    (hg : ContinuousOn (fun q : ℝ × Plane => g q.1 q.2) (Ioi 0 ×ˢ univ)) (y : Plane) :
    ContinuousOn (fun w : HPlane => g w.1 (w.2 - y)) (Ioi 0 ×ˢ univ) := by
  have hmap : Continuous (fun w : HPlane => ((w.1, w.2 - y) : ℝ × Plane)) := by fun_prop
  exact hg.comp hmap.continuousOn fun w hw => ⟨hw.1, mem_univ _⟩

private lemma continuousOn_heatKernel_sub (y : Plane) :
    ContinuousOn (fun w : HPlane => heatKernel w.1 (w.2 - y)) (Ioi 0 ×ˢ univ) :=
  continuousOn_comp_sub heatKernel contDiffOn_heatKernel.continuousOn y

private lemma continuousOn_kern_sub (P : MvPolynomial (Fin 3) ℝ) (y : Plane) :
    ContinuousOn (fun w : HPlane => kern P w.1 (w.2 - y)) (Ioi 0 ×ˢ univ) :=
  continuousOn_comp_sub (kern P) (contDiffOn_kern P).continuousOn y

private lemma continuous_lap_ex {φ : HPlane → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (lap ex φ) := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
  have h : ∀ j, Continuous fun w => fderiv ℝ (fun z => fderiv ℝ φ z (ex j)) w (ex j) := fun j =>
    ((((hφ.fderiv_right h2.ge).clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)
  exact continuous_finsetSum _ fun j _ => h j

private lemma hasCompactSupport_lap_ex {φ : HPlane → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (lap ex φ) := by
  refine HasCompactSupport.intro hc.isCompact fun w hw => ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : w ∉ tsupport (fun z => fderiv ℝ φ z (ex j)) := fun h =>
    hw (tsupport_fderiv_apply_subset ℝ (ex j) h)
  rw [fderiv_of_notMem_tsupport ℝ h, zero_apply]

/-- Integration by parts in space. -/
private lemma setIntegral_heatKernel_mul_lap {φ : HPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y : Plane) {δ : ℝ} (hδ : 0 < δ) :
    ∫ w in Ioi δ ×ˢ univ, heatKernel w.1 (w.2 - y) * lap ex φ w =
      ∫ w in Ioi δ ×ˢ univ, kern (kernDt 1) w.1 (w.2 - y) * φ w := by
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.1 hφ 2
  have i2 := integrableOn_mul_of_continuousOn (continuousOn_heatKernel_sub y)
    (continuous_lap_ex hφ2) (hasCompactSupport_lap_ex hc) hδ
  have i3 := integrableOn_mul_of_continuousOn (continuousOn_kern_sub (kernDt 1) y)
    hφ.continuous hc hδ
  rw [setIntegral_prod_univ i2, setIntegral_prod_univ i3]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  exact integral_heatKernel_mul_lap hφ hc (hδ.trans hτ) y

/-- The fundamental theorem of calculus in time, at a fixed point of space. -/
private lemma integral_Ioi_heatKernel_mul_dt {φ : HPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y x : Plane) {δ : ℝ} (hδ : 0 < δ)
    (h1 : IntegrableOn (fun τ => heatKernel τ (x - y) * fderiv ℝ φ (τ, x) es) (Ioi δ))
    (h3 : IntegrableOn (fun τ => kern (kernDt 1) τ (x - y) * φ (τ, x)) (Ioi δ)) :
    ∫ τ in Ioi δ, heatKernel τ (x - y) * fderiv ℝ φ (τ, x) es =
      -(heatKernel δ (x - y) * φ (δ, x)) -
        ∫ τ in Ioi δ, kern (kernDt 1) τ (x - y) * φ (τ, x) := by
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.1 hφ 2
  have hder : ∀ τ ∈ Ici δ, HasDerivAt (fun τ => heatKernel τ (x - y) * φ (τ, x))
      (kern (kernDt 1) τ (x - y) * φ (τ, x) + heatKernel τ (x - y) * fderiv ℝ φ (τ, x) es)
      τ := by
    intro τ hτ
    have a : HasDerivAt (fun τ => heatKernel τ (x - y)) (kern (kernDt 1) τ (x - y)) τ := by
      have h : (fun s => heatKernel s (x - y)) = fun s => kern 1 s (x - y) :=
        funext fun s => (kern_one _ _).symm
      rw [h]
      exact hasDerivAt_kern_time 1 (hδ.trans_le hτ) (x - y)
    have b : HasDerivAt (fun τ => φ (τ, x)) (fderiv ℝ φ (τ, x) es) τ := by
      have h := (hφ2.differentiable two_ne_zero (τ, x)).hasFDerivAt.comp τ
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) τ x)
      exact h.hasDerivAt.congr_deriv (by simp [es])
    exact a.mul b
  have hlim : Tendsto (fun τ => heatKernel τ (x - y) * φ (τ, x)) atTop (𝓝 0) := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with τ hτ
    have h : (τ, x) ∉ tsupport φ := fun h => by
      have h3 := hR h
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at h3
      exact absurd ((le_abs_self _).trans h3.1) (not_le.2 hτ)
    rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hder (h3.add h1) hlim
  rw [integral_add h3 h1] at h
  linarith only [h]

/-- Integration by parts in time. -/
private lemma setIntegral_heatKernel_mul_dt {φ : HPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y : Plane) {δ : ℝ} (hδ : 0 < δ)
    (hB : Integrable fun x => heatKernel δ (x - y) * φ (δ, x)) :
    ∫ w in Ioi δ ×ˢ univ, heatKernel w.1 (w.2 - y) * fderiv ℝ φ w es =
      -(∫ x, heatKernel δ (x - y) * φ (δ, x)) -
        ∫ w in Ioi δ ×ˢ univ, kern (kernDt 1) w.1 (w.2 - y) * φ w := by
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.1 hφ 2
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
  have hd1 : Continuous fun w => fderiv ℝ φ w es :=
    ((hφ2.fderiv_right h2.ge).clm_apply contDiff_const).continuous
  have i1 := integrableOn_mul_of_continuousOn (continuousOn_heatKernel_sub y) hd1
    (hc.fderiv_apply ℝ es) hδ
  have i3 := integrableOn_mul_of_continuousOn (continuousOn_kern_sub (kernDt 1) y)
    hφ.continuous hc hδ
  have p1 := integrable_prod_of_integrableOn i1
  have p3 := integrable_prod_of_integrableOn i3
  have key : ∀ᵐ x : Plane, ∫ τ in Ioi δ, heatKernel τ (x - y) * fderiv ℝ φ (τ, x) es =
      -(heatKernel δ (x - y) * φ (δ, x)) -
        ∫ τ in Ioi δ, kern (kernDt 1) τ (x - y) * φ (τ, x) := by
    filter_upwards [p1.prod_left_ae, p3.prod_left_ae] with x h1 h3
    exact integral_Ioi_heatKernel_mul_dt hφ hc y x hδ h1 h3
  have q3 : Integrable fun x => ∫ τ in Ioi δ, kern (kernDt 1) τ (x - y) * φ (τ, x) :=
    p3.integral_prod_right
  have s1 : ∫ τ in Ioi δ, ∫ x, heatKernel τ (x - y) * fderiv ℝ φ (τ, x) es =
      ∫ x, ∫ τ in Ioi δ, heatKernel τ (x - y) * fderiv ℝ φ (τ, x) es := integral_integral_swap p1
  have s3 : ∫ τ in Ioi δ, ∫ x, kern (kernDt 1) τ (x - y) * φ (τ, x) =
      ∫ x, ∫ τ in Ioi δ, kern (kernDt 1) τ (x - y) * φ (τ, x) := integral_integral_swap p3
  rw [setIntegral_prod_univ i1, setIntegral_prod_univ i3, s1, s3, integral_congr_ae key,
    integral_sub (f := fun x => -(heatKernel δ (x - y) * φ (δ, x))) hB.neg q3, integral_neg]

private lemma integral_heatKernel_mul_backwardHeat_Ioi {φ : HPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y : Plane) {δ : ℝ} (hδ : 0 < δ) :
    ∫ w in Ioi δ ×ˢ univ, heatKernel w.1 (w.2 - y) * (-fderiv ℝ φ w es - lap ex φ w) =
      ∫ x, heatKernel δ (x - y) * φ (δ, x) := by
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.1 hφ 2
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
  have hd1 : Continuous fun w => fderiv ℝ φ w es :=
    ((hφ2.fderiv_right h2.ge).clm_apply contDiff_const).continuous
  have i1 := integrableOn_mul_of_continuousOn (continuousOn_heatKernel_sub y) hd1
    (hc.fderiv_apply ℝ es) hδ
  have i2 := integrableOn_mul_of_continuousOn (continuousOn_heatKernel_sub y)
    (continuous_lap_ex hφ2) (hasCompactSupport_lap_ex hc) hδ
  have hB : Integrable fun x => heatKernel δ (x - y) * φ (δ, x) := by
    have hcs : HasCompactSupport fun x : Plane => φ (δ, x) := by
      refine HasCompactSupport.intro (hc.isCompact.image continuous_snd) fun x hx => ?_
      exact image_eq_zero_of_notMem_tsupport (f := φ) fun h => hx ⟨(δ, x), h, rfl⟩
    exact (((continuous_heatKernel δ).comp (continuous_id.sub continuous_const)).mul
      (hφ.continuous.comp (Continuous.prodMk_right δ))).integrable_of_hasCompactSupport hcs.mul_left
  have hsplit : ∫ w in Ioi δ ×ˢ univ, heatKernel w.1 (w.2 - y) *
        (-fderiv ℝ φ w es - lap ex φ w) =
      -(∫ w in Ioi δ ×ˢ univ, heatKernel w.1 (w.2 - y) * fderiv ℝ φ w es) -
        ∫ w in Ioi δ ×ˢ univ, heatKernel w.1 (w.2 - y) * lap ex φ w := by
    have j1 : IntegrableOn (fun w : HPlane => -(heatKernel w.1 (w.2 - y) * fderiv ℝ φ w es))
        (Ioi δ ×ˢ univ) := Integrable.neg i1
    rw [← integral_neg, ← integral_sub j1 i2]
    congr 1 with w
    ring
  rw [hsplit, setIntegral_heatKernel_mul_dt hφ hc y hδ hB,
    setIntegral_heatKernel_mul_lap hφ hc y hδ]
  ring

private lemma tendsto_integral_heatKernel_mul {φ : HPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y : Plane) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, heatKernel (δ n) (x - y) * φ (δ n, x)) atTop (𝓝 (φ (0, y))) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  obtain ⟨L, hL⟩ := hφ1.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have hb : Tendsto (fun n => (L : ℝ) * (δ n + 4 * Real.sqrt (δ n))) atTop (𝓝 0) := by
    have h := (hlim.add ((hlim.sqrt).const_mul 4)).const_mul (L : ℝ)
    simpa using h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hb)
  have ht := hδ n
  set t := δ n
  have hG : Integrable fun x => heatKernel t (x - y) := (integrable_heatKernel ht).comp_sub_right y
  have hN : Integrable fun x => ‖x - y‖ * heatKernel t (x - y) :=
    (integrable_norm_mul_heatKernel ht).comp_sub_right y
  have hcs : HasCompactSupport fun x : Plane => φ (t, x) := by
    refine HasCompactSupport.intro (hc.isCompact.image continuous_snd) fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport (f := φ) fun h => hx ⟨(t, x), h, rfl⟩
  have hB : Integrable fun x => heatKernel t (x - y) * φ (t, x) :=
    (((continuous_heatKernel t).comp (continuous_id.sub continuous_const)).mul
      (hφ.continuous.comp (Continuous.prodMk_right t))).integrable_of_hasCompactSupport hcs.mul_left
  have hconst : ∫ x, heatKernel t (x - y) * φ (0, y) = φ (0, y) := by
    rw [integral_mul_const, integral_sub_right_eq_self (heatKernel t) y, integral_heatKernel ht,
      one_mul]
  have hbound : Integrable fun x =>
      (L : ℝ) * (t * heatKernel t (x - y) + ‖x - y‖ * heatKernel t (x - y)) :=
    ((hG.const_mul t).add hN).const_mul _
  calc ‖(∫ x, heatKernel t (x - y) * φ (t, x)) - φ (0, y)‖
      = ‖∫ x, (heatKernel t (x - y) * φ (t, x) - heatKernel t (x - y) * φ (0, y))‖ := by
        rw [integral_sub hB (hG.mul_const _), hconst]
    _ ≤ ∫ x, (L : ℝ) * (t * heatKernel t (x - y) + ‖x - y‖ * heatKernel t (x - y)) := by
        refine norm_integral_le_of_norm_le hbound (ae_of_all _ fun x => ?_)
        have h0 := heatKernel_nonneg ht.le (x - y)
        have h1 : ‖φ (t, x) - φ (0, y)‖ ≤ L * (t + ‖x - y‖) := by
          refine (hL.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
          rw [Prod.norm_def, max_le_iff]
          constructor
          · simp only [Prod.fst_sub, sub_zero, Real.norm_of_nonneg ht.le]
            exact le_add_of_nonneg_right (norm_nonneg _)
          · simp only [Prod.snd_sub]
            exact le_add_of_nonneg_left ht.le
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg h0]
        exact (mul_le_mul_of_nonneg_left h1 h0).trans_eq (by ring)
    _ = (L : ℝ) * (t + ∫ z, ‖z‖ * heatKernel t z) := by
        rw [integral_const_mul, integral_add (hG.const_mul t) hN, integral_const_mul,
          integral_sub_right_eq_self (heatKernel t) y, integral_heatKernel ht, mul_one,
          integral_sub_right_eq_self (fun z => ‖z‖ * heatKernel t z) y]
    _ ≤ (L : ℝ) * (t + 4 * Real.sqrt t) := by
        gcongr
        exact integral_norm_mul_heatKernel_le ht

private lemma integral_heatKernel_mul_backwardHeat_zero {φ : HPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y : Plane) :
    ∫ w in Ioi 0 ×ˢ univ, heatKernel w.1 (w.2 - y) * (-fderiv ℝ φ w es - lap ex φ w) =
      φ (0, y) := by
  set H : HPlane → ℝ := fun w => heatKernel w.1 (w.2 - y) * (-fderiv ℝ φ w es - lap ex φ w)
  have hH : IntegrableOn H (Ioi 0 ×ˢ univ) := by
    have h := integrable_heatKernel_mul_backwardHeat hφ hc 0 y
    simpa only [zero_add, Prod.mk.eta] using h
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hU : ⋃ n, Ioi (δ n) ×ˢ (univ : Set Plane) = Ioi 0 ×ˢ univ := by
    ext w
    simp only [mem_iUnion, mem_prod, mem_Ioi, mem_univ, and_true]
    exact ⟨fun ⟨n, h⟩ => (hδ0 n).trans h, fun h => (hδlim.eventually_lt_const h).exists⟩
  have h1 := tendsto_setIntegral_of_monotone (μ := volume) (f := H)
    (s := fun n => Ioi (δ n) ×ˢ (univ : Set Plane))
    (fun n => measurableSet_Ioi.prod MeasurableSet.univ)
    (fun n m hnm => prod_mono (Ioi_subset_Ioi (by
      simp only [hδ]; gcongr)) Subset.rfl) (hU ▸ hH)
  rw [hU] at h1
  refine tendsto_nhds_unique h1 ?_
  refine (tendsto_integral_heatKernel_mul hφ hc y hδ0 hδlim).congr fun n => ?_
  exact (integral_heatKernel_mul_backwardHeat_Ioi hφ hc y (hδ0 n)).symm

/-- **The heat kernel is the fundamental solution**, in adjoint form:
`∫_{τ>0} ∫ G_τ(x - y) (-∂_s - Δ)η(t + τ, x) dx dτ = η(t, y)`. -/
theorem integral_heatKernel_mul_backwardHeat {η : HPlane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (t : ℝ) (y : Plane) :
    ∫ w in Ioi (0 : ℝ) ×ˢ (univ : Set Plane), heatKernel w.1 (w.2 - y) *
      (-fderiv ℝ η (t + w.1, w.2) es - lap ex η (t + w.1, w.2)) = η (t, y) := by
  set a : HPlane := (t, 0) with ha
  set φ : HPlane → ℝ := fun w => η (w + a) with hφ
  have hφs : ContDiff ℝ ∞ φ := hη.comp (contDiff_id.add contDiff_const)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.addRight a)
  have e1 : ∀ w : HPlane, w + a = (t + w.1, w.2) := fun w =>
    Prod.ext (add_comm _ _) (add_zero _)
  have hd : ∀ w, fderiv ℝ φ w = fderiv ℝ η (w + a) := fun w => fderiv_comp_add_right a
  have hl : ∀ w, lap ex φ w = lap ex η (w + a) := fun w => by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (fun z => fderiv ℝ φ z (ex j)) = fun z => (fun u => fderiv ℝ η u (ex j)) (z + a) :=
      funext fun z => by rw [hd]
    rw [h]
    exact congrArg (fun L : HPlane →L[ℝ] ℝ => L (ex j))
      (fderiv_comp_add_right (𝕜 := ℝ) (f := fun u => fderiv ℝ η u (ex j)) (x := w) a)
  have h := integral_heatKernel_mul_backwardHeat_zero hφs hφc y
  have h0 : φ (0, y) = η (t, y) := by simp only [hφ, e1, add_zero]
  rw [h0] at h
  simpa only [hd, hl, e1] using h

/-- **Gaussian decay of the heat flow of a bounded set**: if `4cS < 1` then
`∫_{|x| ≤ ρ} G_σ(x - y) dx ≤ K e^{-c|y|²}` for `0 < σ ≤ S`. -/
theorem exists_lintegral_heatKernel_le_gauss {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1) (ρ : ℝ) :
    ∃ K : ℝ≥0, ∀ σ ∈ Ioc 0 S, ∀ y : Plane,
      ∫⁻ x in Metric.closedBall 0 ρ, ENNReal.ofReal (heatKernel σ (x - y)) ≤
        K * ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2)) := by
  rcases le_or_gt c 0 with hc0 | hc0
  · refine ⟨1, fun σ hσ y => ?_⟩
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2)) := by
      rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
      exact mul_nonneg (neg_nonneg.2 hc0) (sq_nonneg _)
    rw [ENNReal.coe_one, one_mul]
    exact (setLIntegral_le_lintegral _ _).trans
      ((lintegral_heatKernel_sub_right hσ.1 y).le.trans h1)
  -- `θ ∈ (4cS, 1)` and `1 + a = θ / (4Sc)`
  set θ : ℝ := (1 + 4 * c * S) / 2 with hθ
  have h4 : 0 < 4 * c * S := by positivity
  have hθ0 : 0 < θ := by rw [hθ]; linarith only [h4]
  have hθ1 : 0 < 1 - θ := by rw [hθ]; linarith only [hc]
  have hθc : 4 * c * S < θ := by rw [hθ]; linarith only [hc]
  set a : ℝ := θ / (4 * S * c) - 1 with ha
  have ha0 : 0 < a := by
    rw [ha, sub_pos, one_lt_div (by positivity)]; linarith only [hθc]
  set M : ℝ := (1 - θ)⁻¹ * Real.exp (c * (1 + a⁻¹) * ρ ^ 2) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M.toNNReal, fun σ hσ y => ?_⟩
  have hσ0 : 0 < σ := hσ.1
  have hσ' : 0 < σ / (1 - θ) := by positivity
  have key : ∀ x ∈ Metric.closedBall (0 : Plane) ρ, heatKernel σ (x - y) ≤
      M * Real.exp (-c * ‖y‖ ^ 2) * heatKernel (σ / (1 - θ)) (x - y) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    set r := ‖x - y‖ with hr
    have hy : ‖y‖ ≤ r + ρ := by
      have h := norm_le_norm_add_norm_sub x y
      linarith only [h, hx, hr]
    have hsq : ‖y‖ ^ 2 ≤ (1 + a) * r ^ 2 + (1 + a⁻¹) * ρ ^ 2 := by
      have h1 : ‖y‖ ^ 2 ≤ (r + ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      have h2 : (1 + a) * r ^ 2 + (1 + a⁻¹) * ρ ^ 2 - (r + ρ) ^ 2 = (a * r - ρ) ^ 2 / a := by
        field_simp
        ring
      have h3 : 0 ≤ (a * r - ρ) ^ 2 / a := by positivity
      linarith only [h1, h2, h3]
    have hca : c * (1 + a) = θ / (4 * S) := by
      rw [ha]; field_simp; ring
    have hexp : -(r ^ 2) / (4 * σ) ≤ c * (1 + a⁻¹) * ρ ^ 2 + -c * ‖y‖ ^ 2 +
        -(r ^ 2) / (4 * (σ / (1 - θ))) := by
      have h1 : -(r ^ 2) / (4 * (σ / (1 - θ))) = -((1 - θ) * r ^ 2 / (4 * σ)) := by
        field_simp
      have h2 : θ * r ^ 2 / (4 * S) ≤ θ * r ^ 2 / (4 * σ) := by
        gcongr
        exact hσ.2
      have h3 : c * ‖y‖ ^ 2 ≤ θ * r ^ 2 / (4 * S) + c * (1 + a⁻¹) * ρ ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hsq hc0.le
        have h' : θ * r ^ 2 / (4 * S) = c * (1 + a) * r ^ 2 := by rw [hca]; ring
        linarith only [h, h']
      have h5 : -(r ^ 2) / (4 * σ) =
          -(θ * r ^ 2 / (4 * σ)) + -((1 - θ) * r ^ 2 / (4 * σ)) := by ring
      linarith only [h1, h2, h3, h5]
    have hpre : (4 * Real.pi * σ)⁻¹ = (1 - θ)⁻¹ * (4 * Real.pi * (σ / (1 - θ)))⁻¹ := by
      field_simp
    have h := Real.exp_le_exp.2 hexp
    rw [Real.exp_add, Real.exp_add] at h
    unfold heatKernel
    rw [← hr, hM, hpre]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    ring
  calc ∫⁻ x in Metric.closedBall 0 ρ, ENNReal.ofReal (heatKernel σ (x - y))
      ≤ ∫⁻ x in Metric.closedBall 0 ρ, ENNReal.ofReal (M * Real.exp (-c * ‖y‖ ^ 2)) *
          ENNReal.ofReal (heatKernel (σ / (1 - θ)) (x - y)) := by
        refine setLIntegral_mono' measurableSet_closedBall fun x hx => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (key x hx)
    _ ≤ ENNReal.ofReal (M * Real.exp (-c * ‖y‖ ^ 2)) := by
        refine (setLIntegral_le_lintegral _ _).trans_eq ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heatKernel_sub_right hσ',
          mul_one]
    _ = _ := by
        rw [ENNReal.ofReal_mul hM0]
        rfl

end Magnetic
