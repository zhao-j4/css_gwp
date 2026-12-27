module

public import css_gwp.Magnetic.LinearDefs
import css_gwp.Magnetic.HeatEquation.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The heat potential

`heatPot f (t, y) = ∫_{τ>0} ∫ G_τ(x - y) f(t + τ, x) dx dτ` solves the adjoint heat equation
`(-∂_s - Δ)u = f` for a test function `f`, and has Gaussian decay on short time intervals.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Convolution

namespace Magnetic

open Heat

private noncomputable def potKer (v : HPlane) : ℝ :=
  (Ioi 0 ×ˢ univ : Set HPlane).indicator (fun w => heatKernel w.1 w.2) v

/-- The heat potential `u(t, y) = ∫_{τ>0} ∫ G_τ(x - y) f(t + τ, x) dx dτ`, which solves
`(-∂_s - Δ)u = f`. -/
noncomputable def heatPot (f : HPlane → ℝ) (z : HPlane) : ℝ :=
  ∫ v, potKer v * f (z + v)

private lemma locallyIntegrable_potKer_neg : LocallyIntegrable fun v : HPlane => potKer (-v) := by
  have : (volume : Measure HPlane).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)
  have h : LocallyIntegrable potKer := by
    refine locallyIntegrable_iff.2 fun k hk => ?_
    obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
    have h1 : IntegrableOn (fun w : HPlane => heatKernel w.1 w.2) (Ioc 0 R ×ˢ univ) := by
      have h := integrableOn_heatKernel_strip R 0
      simpa only [sub_zero] using h
    unfold potKer
    rw [IntegrableOn, integrable_indicator_iff (measurableSet_Ioi.prod MeasurableSet.univ),
      IntegrableOn, Measure.restrict_restrict (measurableSet_Ioi.prod MeasurableSet.univ)]
    refine h1.mono_set fun w hw => ?_
    have h3 := hR hw.2
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at h3
    exact ⟨⟨hw.1.1, (le_abs_self _).trans h3.1⟩, mem_univ _⟩
  refine locallyIntegrable_iff.2 fun k hk => ?_
  have h2 := (Measure.measurePreserving_neg (volume : Measure HPlane)).integrableOn_comp_preimage
    (MeasurableEquiv.neg HPlane).measurableEmbedding (f := potKer) (s := Neg.neg '' k)
  rw [neg_injective.preimage_image] at h2
  exact h2.2 (h.integrableOn_isCompact (hk.image continuous_neg))

private lemma integrable_potKer_mul {f : HPlane → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (z : HPlane) : Integrable fun v => potKer v * f (z + v) := by
  have : (volume : Measure HPlane).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)
  have h := (hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_potKer_neg hf z).integrable.comp_neg
  refine h.congr (ae_of_all _ fun v => ?_)
  simp [sub_neg_eq_add]

private lemma heatPot_eq_convolution (f : HPlane → ℝ) :
    heatPot f = (fun v : HPlane => potKer (-v)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  have : (volume : Measure HPlane).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)
  funext z
  rw [convolution_def, heatPot, ← integral_neg_eq_self]
  simp [sub_eq_add_neg]

/-- The heat potential of a test function is smooth. -/
theorem contDiff_heatPot {f : HPlane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (heatPot f) := by
  have : (volume : Measure HPlane).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)
  rw [heatPot_eq_convolution]
  exact hc.contDiff_convolution_right _ locallyIntegrable_potKer_neg hf

/-- Derivatives of the heat potential fall on the source. -/
theorem fderiv_heatPot {f : HPlane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (z v : HPlane) : fderiv ℝ (heatPot f) z v = heatPot (fun u => fderiv ℝ f u v) z := by
  have : (volume : Measure HPlane).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  rw [heatPot_eq_convolution, heatPot_eq_convolution,
    (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      locallyIntegrable_potKer_neg hf1 z).fderiv]
  exact convolution_precompR_apply _ locallyIntegrable_potKer_neg (hc.fderiv ℝ)
    (hf1.continuous_fderiv one_ne_zero) z v

private lemma heatPot_eq_setIntegral (f : HPlane → ℝ) (t : ℝ) (y : Plane) :
    heatPot f (t, y) =
      ∫ w in Ioi (0 : ℝ) ×ˢ univ, heatKernel w.1 (w.2 - y) * f (t + w.1, w.2) := by
  have : (volume : Measure HPlane).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)
  rw [heatPot, ← integral_sub_right_eq_self _ ((0, y) : HPlane),
    ← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have e1 : ((t, y) : HPlane) + (w - (0, y)) = (t + w.1, w.2) := by
    ext <;> simp
  by_cases hw : 0 < w.1
  · have h1 : w - ((0, y) : HPlane) ∈ (Ioi 0 ×ˢ univ : Set HPlane) := by simpa using hw
    have h2 : w ∈ (Ioi 0 ×ˢ univ : Set HPlane) := by simpa using hw
    simp only [potKer, indicator_of_mem h1, indicator_of_mem h2, e1, Prod.fst_sub, Prod.snd_sub,
      sub_zero]
  · have h1 : w - ((0, y) : HPlane) ∉ (Ioi 0 ×ˢ univ : Set HPlane) := by simpa using hw
    have h2 : w ∉ (Ioi 0 ×ˢ univ : Set HPlane) := by simpa using hw
    simp only [potKer, indicator_of_notMem h1, indicator_of_notMem h2, zero_mul]

/-- The heat potential solves the adjoint heat equation `(-∂_s - Δ)u = g`. -/
theorem backwardHeat_heatPot {g : HPlane → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (z : HPlane) :
    -fderiv ℝ (heatPot g) z es - lap ex (heatPot g) z = g z := by
  have hd : ∀ (f : HPlane → ℝ) (v : HPlane), ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun u => fderiv ℝ f u v := fun f v hf =>
    (hf.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  have hdc : ∀ (f : HPlane → ℝ) (v : HPlane), HasCompactSupport f →
      HasCompactSupport fun u => fderiv ℝ f u v := fun f v hf => hf.fderiv_apply ℝ v
  set g2 : Fin 2 → HPlane → ℝ := fun j u => fderiv ℝ (fun w => fderiv ℝ g w (ex j)) u (ex j)
    with hg2
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ (heatPot g) y (ex j)) z (ex j) =
      heatPot (g2 j) z := fun j => by
    have h : (fun y => fderiv ℝ (heatPot g) y (ex j)) = heatPot fun u => fderiv ℝ g u (ex j) :=
      funext fun y => fderiv_heatPot hg hc y (ex j)
    rw [h, fderiv_heatPot (hd g _ hg) (hdc g _ hc)]
  have i1 : Integrable fun v => potKer v * fderiv ℝ g (z + v) es :=
    integrable_potKer_mul (hd g es hg).continuous (hdc g es hc) z
  have i2 : ∀ j, Integrable fun v => potKer v * g2 j (z + v) := fun j =>
    integrable_potKer_mul (hd _ _ (hd g _ hg)).continuous (hdc _ _ (hdc g _ hc)) z
  have hsum : -fderiv ℝ (heatPot g) z es - lap ex (heatPot g) z =
      heatPot (fun u => -fderiv ℝ g u es - lap ex g u) z := by
    have i3 : Integrable fun v => ∑ j, potKer v * g2 j (z + v) :=
      integrable_finsetSum _ fun j _ => i2 j
    have i4 : Integrable fun v => -(potKer v * fderiv ℝ g (z + v) es) := i1.neg
    rw [fderiv_heatPot hg hc, lap]
    simp only [h2, heatPot]
    rw [← integral_finsetSum _ (fun j _ => i2 j), ← integral_neg, ← integral_sub i4 i3]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [lap, hg2, mul_sub, mul_neg, Finset.mul_sum]
  rw [hsum]
  obtain ⟨t, y⟩ := z
  rw [heatPot_eq_setIntegral]
  exact integral_heatKernel_mul_backwardHeat hg hc t y

/-- The heat potential vanishes after the source does. -/
theorem heatPot_eq_zero {f : HPlane → ℝ} {T : ℝ} (hf : ∀ z : HPlane, T ≤ z.1 → f z = 0)
    {z : HPlane} (hz : T ≤ z.1) : heatPot f z = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ (Ioi 0 ×ˢ univ : Set HPlane)
  · have h : T ≤ (z + v).1 := by
      have h0 : (0 : ℝ) < v.1 := hv.1
      rw [Prod.fst_add]; linarith only [hz, h0]
    simp [hf _ h]
  · simp [potKer, indicator_of_notMem hv]

/-- Gaussian decay of the heat potential of a compactly supported function which vanishes for
`s ≥ S`, where `4cS < 1`. -/
theorem exists_abs_heatPot_le {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1) {f : HPlane → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfS : ∀ z : HPlane, S ≤ z.1 → f z = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : HPlane, 0 ≤ z.1 → |heatPot f z| ≤ K * Real.exp (-c * ‖z.2‖ ^ 2) := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨K, hK⟩ := exists_lintegral_heatKernel_le_gauss hS hc R
  refine ⟨M * K * S, by positivity, fun z hz => ?_⟩
  set y := z.2 with hy
  set F : HPlane → ℝ≥0∞ := (Ioc 0 S ×ˢ univ : Set HPlane).indicator fun v =>
    (Metric.closedBall (0 : Plane) R).indicator
      (fun x => ENNReal.ofReal (heatKernel v.1 (x - y))) (v.2 + y) with hF
  have hle : ∀ v, ‖potKer v * f (z + v)‖ₑ ≤ ENNReal.ofReal M * F v := by
    intro v
    by_cases hv : v ∈ (Ioi 0 ×ˢ univ : Set HPlane)
    swap
    · simp [potKer, indicator_of_notMem hv]
    have h0 : (0 : ℝ) < v.1 := hv.1
    by_cases hfv : f (z + v) = 0
    · simp [hfv]
    have h1 : v.1 ≤ S := by
      by_contra h
      refine hfv (hfS _ ?_)
      rw [Prod.fst_add]; linarith only [h, hz]
    have h2 : v.2 + y ∈ Metric.closedBall (0 : Plane) R := by
      have h3 := hR (subset_tsupport f hfv)
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at h3
      rw [mem_closedBall_zero_iff, hy, add_comm]
      exact h3.2
    have h4 : v ∈ (Ioc 0 S ×ˢ univ : Set HPlane) := ⟨⟨h0, h1⟩, mem_univ _⟩
    rw [hF, indicator_of_mem h4, indicator_of_mem h2, add_sub_cancel_right, eNorm_mul, mul_comm]
    refine mul_le_mul' ?_ ?_
    · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM _)
    · rw [potKer, indicator_of_mem hv, Real.eNorm_of_nonneg (heatKernel_nonneg h0.le _)]
  have hGm : Measurable fun v : HPlane => (Metric.closedBall (0 : Plane) R).indicator
      (fun x => ENNReal.ofReal (heatKernel v.1 (x - y))) (v.2 + y) := by
    have h : (fun v : HPlane => (Metric.closedBall (0 : Plane) R).indicator
        (fun x => ENNReal.ofReal (heatKernel v.1 (x - y))) (v.2 + y)) =
        (Prod.snd ⁻¹' ((fun x => x + y) ⁻¹' Metric.closedBall (0 : Plane) R)).indicator
          fun v : HPlane => ENNReal.ofReal (heatKernel v.1 v.2) := by
      funext v
      by_cases hv : v.2 + y ∈ Metric.closedBall (0 : Plane) R
      · have hv' : v ∈ Prod.snd ⁻¹' ((fun x => x + y) ⁻¹' Metric.closedBall (0 : Plane) R) := hv
        rw [indicator_of_mem hv, indicator_of_mem hv', add_sub_cancel_right]
      · have hv' : v ∉ Prod.snd ⁻¹' ((fun x => x + y) ⁻¹' Metric.closedBall (0 : Plane) R) := hv
        rw [indicator_of_notMem hv, indicator_of_notMem hv']
    rw [h]
    exact (ENNReal.measurable_ofReal.comp (show Measurable fun w : HPlane => heatKernel w.1 w.2 from
      measurable_heatKernel_uncurry)).indicator
      (measurable_snd (measurableSet_closedBall.preimage (measurable_add_const y)))
  have hFint : ∫⁻ v, F v ≤ ENNReal.ofReal S * (K * ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2))) := by
    rw [hF, lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
      Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hGm.aemeasurable]
    refine (setLIntegral_mono' (g := fun _ => K * ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2)))
      measurableSet_Ioc fun σ hσ => ?_).trans_eq ?_
    · refine le_trans (le_of_eq ?_) (hK σ hσ y)
      rw [← lintegral_indicator measurableSet_closedBall,
        ← lintegral_add_right_eq_self (μ := volume) ((Metric.closedBall (0 : Plane) R).indicator
          fun x => ENNReal.ofReal (heatKernel σ (x - y))) y]
    · rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  have h : ‖heatPot f z‖ₑ ≤ ENNReal.ofReal (M * K * S * Real.exp (-c * ‖y‖ ^ 2)) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hle).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hFint).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hM0, ENNReal.ofReal_coe_nnreal]
    ring
  rw [Real.eNorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

end Magnetic
