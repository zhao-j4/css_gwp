module

public import css_gwp.Caloric.Existence.Tools
public import css_gwp.Magnetic.Heat.Smoothing
public import css_gwp.Magnetic.LinearDefs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The spatial derivative of the Duhamel integral

For a source with `‖N(r)‖_{L⁴} ≤ K r^{-3/4}` one may differentiate
`∫₀^s e^{(s-r)Δ} N(r) dr` under the integral sign.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Existence

open Magnetic.Heat

/-- `r^{-3/4} (s - r)^{-3/4}` is integrable on `(0, s)`. -/
theorem integrableOn_beta {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r : ℝ => (s - r) ^ (-(3 / 4) : ℝ) * r ^ (-(3 / 4) : ℝ)) (Ioo 0 s) := by
  have h1 : IntegrableOn (fun r : ℝ => r ^ (-(3 / 4) : ℝ)) (Ioo 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have h2 : IntegrableOn (fun r : ℝ => (s - r) ^ (-(3 / 4) : ℝ)) (Ioo 0 s) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s)
      (show (-1 : ℝ) < -(3 / 4) by norm_num)).comp_sub_left s
    rw [sub_zero, sub_self] at h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).1 h.symm
  refine Integrable.mono' ((h1.add h2).const_mul ((s / 2) ^ (-(3 / 4) : ℝ)))
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := hr.1
  have hsr : 0 < s - r := sub_pos.2 hr.2
  have a0 : 0 ≤ (s - r) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hsr.le _
  have b0 : 0 ≤ r ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hr0.le _
  have c0 : 0 ≤ (s / 2) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (mul_nonneg a0 b0), Pi.add_apply]
  rcases le_total r (s / 2) with h | h
  · have h3 : (s - r) ^ (-(3 / 4) : ℝ) ≤ (s / 2) ^ (-(3 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_right h3 b0).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right a0) c0)
  · have h3 : r ^ (-(3 / 4) : ℝ) ≤ (s / 2) ^ (-(3 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h (by norm_num)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h3 a0).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left b0) c0)

variable {S : ℝ} {N : HPlane → ℂ} {K : ℝ≥0∞}

/-- The slices of a source with `‖N(r)‖_{L⁴} ≤ K r^{-3/4}` are in `L⁴`. -/
private lemma memLp_source_slice (hK : K ≠ ⊤)
    (hNr : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => N (r, x)) 4 volume ≤
      K * ENNReal.ofReal (r ^ (-(3 / 4) : ℝ))) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    MemLp (fun y => N (r, y)) 4 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    ((hNr r hr).trans_lt (ENNReal.mul_lt_top hK.lt_top ENNReal.ofReal_lt_top))

/-- The bound `‖N(r)‖_{L⁴} ≤ K r^{-3/4}` in real numbers. -/
private lemma toReal_eLpNorm_source_le (hK : K ≠ ⊤)
    (hNr : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => N (r, x)) 4 volume ≤
      K * ENNReal.ofReal (r ^ (-(3 / 4) : ℝ))) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    (eLpNorm (fun y => N (r, y)) 4 volume).toReal ≤ K.toReal * r ^ (-(3 / 4) : ℝ) := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) (hNr r hr)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.1.le _)] at this

/-- `r ↦ ∫ k(s - r, y - z) N(r, z) dz` is measurable on `(0, s)`. -/
private lemma aestronglyMeasurable_kernel_source (hN : ContinuousOn N (slab S)) {s : ℝ}
    (hs : s ≤ S) {k : ℝ → Plane → ℝ} (hk : Measurable fun q : ℝ × Plane => k q.1 q.2)
    (y : Plane) :
    AEStronglyMeasurable (fun r => ∫ z, k (s - r) (y - z) • N (r, z))
      (volume.restrict (Ioo 0 s)) := by
  have hNm : AEStronglyMeasurable N ((volume.restrict (Ioo 0 s)).prod volume) := by
    have e : (volume.restrict (Ioo 0 s)).prod (volume : Measure Plane) =
        volume.restrict (Ioo 0 s ×ˢ univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    exact (hN.mono (prod_mono (Ioo_subset_Ioo_right hs) Subset.rfl)).aestronglyMeasurable
      (measurableSet_Ioo.prod MeasurableSet.univ)
  have hm : Measurable fun q : ℝ × Plane => k (s - q.1) (y - q.2) :=
    hk.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
  exact (hm.aestronglyMeasurable.smul hNm).integral_prod_right'

/-- The integrand of the Duhamel integral is integrable in heat-time. -/
theorem integrable_duhamel_integrand (hN : ContinuousOn N (slab S)) (hK : K ≠ ⊤)
    (hNr : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => N (r, x)) 4 volume ≤
      K * ENNReal.ofReal (r ^ (-(3 / 4) : ℝ)))
    {s : ℝ} (hs : s ∈ Ioo 0 S) (x : Plane) :
    IntegrableOn (fun r => heat (s - r) (fun y => N (r, y)) x) (Ioo 0 s) := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  set μ := volume.restrict (Ioo 0 s) with hμ
  have hmem : ∀ r ∈ Ioo 0 s, r ∈ Ioo 0 S := fun r hr => ⟨hr.1, hr.2.trans hs.2⟩
  have hN4 : ∀ r ∈ Ioo 0 s, MemLp (fun y => N (r, y)) 4 volume := fun r hr =>
    memLp_source_slice hK hNr (hmem r hr)
  have hNn : ∀ r ∈ Ioo 0 s,
      (eLpNorm (fun y => N (r, y)) 4 volume).toReal ≤ K.toReal * r ^ (-(3 / 4) : ℝ) :=
    fun r hr => toReal_eLpNorm_source_le hK hNr (hmem r hr)
  have h4r : -((4 : ℝ≥0∞)⁻¹).toReal = -(1 / 4) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hker : ∀ (k : ℝ → Plane → ℝ), Measurable (fun q : ℝ × Plane => k q.1 q.2) → ∀ y : Plane,
      AEStronglyMeasurable (fun r => ∫ z, k (s - r) (y - z) • N (r, z)) μ := fun k hk y =>
    aestronglyMeasurable_kernel_source hN hs.2.le hk y
  have hi : IntegrableOn (fun r : ℝ => K.toReal *
      ((s - r) ^ (-(3 / 4) : ℝ) * r ^ (-(3 / 4) : ℝ)) * s ^ (1 / 2 : ℝ)) (Ioo 0 s) :=
    ((integrableOn_beta hs.1).const_mul _).mul_const _
  refine Integrable.mono' hi (hker heatKernel measurable_heatKernel_uncurry x) (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_)
  have hsr : 0 < s - r := sub_pos.2 hr.2
  refine (norm_heat_le_of_memLp hsr h14 (hN4 r hr) x).trans ?_
  rw [h4r]
  have h1 : (s - r) ^ (-(1 / 4) : ℝ) ≤ (s - r) ^ (-(3 / 4) : ℝ) * s ^ (1 / 2 : ℝ) := by
    have e : (s - r) ^ (-(1 / 4) : ℝ) =
        (s - r) ^ (-(3 / 4) : ℝ) * (s - r) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hsr]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hsr.le (by linarith [hr.1]) (by norm_num))
      (Real.rpow_nonneg hsr.le _)
  refine (mul_le_mul h1 (hNn r hr) ENNReal.toReal_nonneg
    (mul_nonneg (Real.rpow_nonneg hsr.le _) (Real.rpow_nonneg hs.1.le _))).trans_eq ?_
  ring

/-- The spatial derivative of the Duhamel integral, and the bound for it. -/
theorem fderiv_duhamel (hN : ContinuousOn N (slab S)) (hK : K ≠ ⊤)
    (hNr : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => N (r, x)) 4 volume ≤
      K * ENNReal.ofReal (r ^ (-(3 / 4) : ℝ)))
    {s : ℝ} (hs : s ∈ Ioo 0 S) (x : Plane) (j : Fin 2) :
    DifferentiableAt ℝ (fun y => duhamel N (s, y)) x ∧
      ‖fderiv ℝ (fun y => duhamel N (s, y)) x (e j)‖ₑ ≤ ∫⁻ r in Ioo 0 s,
        ‖fderiv ℝ (heat (s - r) (fun y => N (r, y))) x (e j)‖ₑ := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  set μ := volume.restrict (Ioo 0 s) with hμ
  have hmem : ∀ r ∈ Ioo 0 s, r ∈ Ioo 0 S := fun r hr => ⟨hr.1, hr.2.trans hs.2⟩
  have hN4 : ∀ r ∈ Ioo 0 s, MemLp (fun y => N (r, y)) 4 volume := fun r hr =>
    memLp_source_slice hK hNr (hmem r hr)
  have hNn : ∀ r ∈ Ioo 0 s,
      (eLpNorm (fun y => N (r, y)) 4 volume).toReal ≤ K.toReal * r ^ (-(3 / 4) : ℝ) :=
    fun r hr => toReal_eLpNorm_source_le hK hNr (hmem r hr)
  have hker : ∀ (k : ℝ → Plane → ℝ), Measurable (fun q : ℝ × Plane => k q.1 q.2) → ∀ y : Plane,
      AEStronglyMeasurable (fun r => ∫ z, k (s - r) (y - z) • N (r, z)) μ := fun k hk y =>
    aestronglyMeasurable_kernel_source hN hs.2.le hk y
  set F : Plane → ℝ → ℂ := fun y r => heat (s - r) (fun z => N (r, z)) y with hF
  set F' : Plane → ℝ → Plane →L[ℝ] ℂ :=
    fun y r => fderiv ℝ (heat (s - r) (fun z => N (r, z))) y with hF'
  have hFm : ∀ y, AEStronglyMeasurable (F y) μ := fun y =>
    hker heatKernel measurable_heatKernel_uncurry y
  have hFi : Integrable (F x) μ := integrable_duhamel_integrand hN hK hNr hs x
  have hF'm : AEStronglyMeasurable (F' x) μ := by
    have h : ∀ i : Fin 2, AEStronglyMeasurable
        (fun r => dheat i (s - r) (fun z => N (r, z)) x) μ := fun i =>
      hker (dHeatKernel i) (measurable_dHeatKernel_uncurry i) x
    have hs2 : AEStronglyMeasurable (fun r => ∑ i : Fin 2,
        ContinuousLinearMap.smulRight (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)
          (dheat i (s - r) (fun z => N (r, z)) x)) μ := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      have hc : Continuous fun w : ℂ =>
          ContinuousLinearMap.smulRight (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) w :=
        isBoundedBilinearMap_smulRight.continuous.comp (continuous_const.prodMk continuous_id)
      exact hc.comp_aestronglyMeasurable (h i)
    refine hs2.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_)
    have hsr : 0 < s - r := sub_pos.2 hr.2
    have hadm := heatAdm_of_memLp h14 (hN4 r hr)
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = ∑ i : Fin 2, v i • e i := by
      ext i
      fin_cases i <;> simp [e]
    conv_rhs => rw [hv]
    simp only [hF', map_sum, map_smul, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_heat_apply hadm hsr]
    rfl
  have hbound : ∀ᵐ r ∂μ, ∀ y ∈ (univ : Set Plane),
      ‖F' y r‖ ≤ 4 * K.toReal * ((s - r) ^ (-(3 / 4) : ℝ) * r ^ (-(3 / 4) : ℝ)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr y _ => ?_
    have hsr : 0 < s - r := sub_pos.2 hr.2
    refine (norm_fderiv_le_of_forall (F' y r) (K := 2 * (s - r) ^ (-(3 / 4) : ℝ) *
      (K.toReal * r ^ (-(3 / 4) : ℝ))) fun i => ?_).trans_eq (by ring)
    refine (norm_fderiv_heat_le_of_memLp hsr h14 (hN4 r hr) i y).trans ?_
    rw [show -(1 / 2) - ((4 : ℝ≥0∞)⁻¹).toReal = -(3 / 4 : ℝ) by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num]
    exact mul_le_mul_of_nonneg_left (hNn r hr)
      (mul_nonneg zero_le_two (Real.rpow_nonneg hsr.le _))
  have hdiff : ∀ᵐ r ∂μ, ∀ y ∈ (univ : Set Plane), HasFDerivAt (F · r) (F' y r) y := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr y _ => ?_
    have hsr : 0 < s - r := sub_pos.2 hr.2
    exact ((differentiable_heat (heatAdm_of_memLp h14 (hN4 r hr)) hsr) y).hasFDerivAt
  have hbi : Integrable (fun r => 4 * K.toReal *
      ((s - r) ^ (-(3 / 4) : ℝ) * r ^ (-(3 / 4) : ℝ))) μ := (integrableOn_beta hs.1).const_mul _
  have hd : HasFDerivAt (fun y => ∫ r, F y r ∂μ) (∫ r, F' x r ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) univ_mem
      (Eventually.of_forall hFm) hFi hF'm hbound hbi hdiff
  have e : (fun y => duhamel N (s, y)) = fun y => ∫ r, F y r ∂μ := rfl
  have hF'i : Integrable (F' x) μ :=
    Integrable.mono' hbi hF'm (hbound.mono fun r hr => hr x (mem_univ _))
  refine ⟨e ▸ hd.differentiableAt, ?_⟩
  rw [e, hd.fderiv, ContinuousLinearMap.integral_apply hF'i]
  exact eNorm_integral_le_lintegral_eNorm _

end Magnetic.Existence
