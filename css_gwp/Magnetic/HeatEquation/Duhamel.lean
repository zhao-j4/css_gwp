module

public import css_gwp.Magnetic.HeatEquation.Homogeneous

/-!
# The Duhamel integral as a distributional solution of the inhomogeneous heat equation

If `4cS < 1` and `e^{-c|y|²} N ∈ L¹((0, S) × ℝ²)`, then
`Φ(s) = ∫₀^s e^{(s-s')Δ} N(s') ds'` solves `(∂_s - Δ)Φ = N` on `[0, S) × ℝ²` with zero data,
satisfies Tychonoff's growth condition, and attains `0` in `L¹_loc`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

/-- The integrand `1_{0 < s' < s} G_{s-s'}(x - y) N(s', y)` of the Duhamel integral. -/
@[expose] noncomputable def duhamelKer (N : HPlane → ℂ) (z w : HPlane) : ℂ :=
  if w.1 ∈ Ioo 0 z.1 then heatKernel (z.1 - w.1) (z.2 - w.2) • N w else 0

private lemma stronglyMeasurable_duhamelKer {N : HPlane → ℂ} (hN : StronglyMeasurable N) :
    StronglyMeasurable fun p : HPlane × HPlane => duhamelKer N p.1 p.2 := by
  have hk : Measurable fun p : HPlane × HPlane => heatKernel (p.1.1 - p.2.1) (p.1.2 - p.2.2) :=
    measurable_heatKernel_uncurry.comp
      (f := fun p : HPlane × HPlane => (p.1.1 - p.2.1, p.1.2 - p.2.2)) (by fun_prop)
  refine StronglyMeasurable.ite ?_ (hk.stronglyMeasurable.smul (hN.comp_measurable measurable_snd))
    stronglyMeasurable_const
  exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst))

/-- The majorant of the Duhamel integral. -/
@[expose] noncomputable def duhamelMaj (N : HPlane → ℂ) (z : HPlane) : ℝ≥0∞ :=
  ∫⁻ w, ‖duhamelKer N z w‖ₑ

private lemma measurable_duhamelMaj {N : HPlane → ℂ} (hN : StronglyMeasurable N) :
    Measurable (duhamelMaj N) :=
  (stronglyMeasurable_duhamelKer hN).eNorm.lintegral_prod_right'

private lemma duhamelMaj_eq {N : HPlane → ℂ} (hN : StronglyMeasurable N) (s : ℝ) (x : Plane) :
    duhamelMaj N (s, x) =
      ∫⁻ t in Ioo 0 s, heatL (s - t) (fun y => ‖N (t, y)‖ₑ) x := by
  have hm : Measurable fun w => ‖duhamelKer N (s, x) w‖ₑ :=
    ((stronglyMeasurable_duhamelKer hN).comp_measurable
      (measurable_prodMk_left (x := ((s, x) : HPlane)))).eNorm
  rw [duhamelMaj, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioo 0 s
  · rw [indicator_of_mem ht, heatL]
    refine lintegral_congr fun y => ?_
    simp only [duhamelKer]
    rw [ite_eq_left (show (t, y).1 ∈ Ioo 0 (s, x).1 from ht), eNorm_smul,
      Real.eNorm_of_nonneg (heatKernel_nonneg (sub_nonneg.2 ht.2.le) _)]
  · rw [indicator_of_notMem ht]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)
    simp only [duhamelKer]
    rw [ite_eq_right (show (t, y).1 ∉ Ioo 0 (s, x).1 from ht), eNorm_zero, Pi.zero_apply]

private lemma duhamel_eq_integral_integral (N : HPlane → ℂ) (z : HPlane) :
    duhamel N z = ∫ t, ∫ y, duhamelKer N z (t, y) := by
  rw [duhamel, ← integral_indicator measurableSet_Ioo]
  congr 1
  funext t
  by_cases ht : t ∈ Ioo 0 z.1
  · rw [indicator_of_mem ht, heat]
    simp only [duhamelKer, ite_eq_left ht]
  · rw [indicator_of_notMem ht]
    simp only [duhamelKer, ite_eq_right ht, integral_zero]

private lemma stronglyMeasurable_duhamel {N : HPlane → ℂ} (hN : StronglyMeasurable N) :
    StronglyMeasurable (duhamel N) := by
  have h1 : StronglyMeasurable fun p : (HPlane × ℝ) × Plane =>
      duhamelKer N p.1.1 (p.1.2, p.2) :=
    (stronglyMeasurable_duhamelKer hN).comp_measurable
      (g := fun p : (HPlane × ℝ) × Plane => (p.1.1, (p.1.2, p.2))) (by fun_prop)
  have h2 := (h1.integral_prod_right' (ν := volume)).integral_prod_right' (ν := volume)
  rw [show duhamel N = fun z => ∫ t, ∫ y, duhamelKer N z (t, y) from
    funext (duhamel_eq_integral_integral N)]
  exact h2

private lemma enorm_duhamel_le {N : HPlane → ℂ} (hN : StronglyMeasurable N) (z : HPlane) :
    ‖duhamel N z‖ₑ ≤ duhamelMaj N z := by
  obtain ⟨s, x⟩ := z
  rw [duhamelMaj_eq hN, duhamel]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_)
  exact enorm_heat_le _ (sub_nonneg.2 ht.2.le) _ _

/-- The slices of the majorant are controlled by the forcing on earlier times. -/
private lemma lintegral_mul_duhamelMaj_le {S c : ℝ} {N : HPlane → ℂ} (hN : StronglyMeasurable N)
    (μ : Measure Plane) [SFinite μ] (φ : Plane → ℝ≥0∞) (M : ℝ≥0) (hφ : Measurable φ)
    (h : ∀ σ ∈ Ioc 0 S, ∀ y, ∫⁻ x, φ x * ENNReal.ofReal (heatKernel σ (x - y)) ∂μ ≤
      M * gaussW c y) (s : ℝ) (hs : s ∈ Ioo 0 S) :
    ∫⁻ x, φ x * duhamelMaj N (s, x) ∂μ ≤
      M * ∫⁻ w in Ioo 0 s ×ˢ univ, gaussW c w.2 * ‖N w‖ₑ := by
  have hk1 : Measurable fun p : (Plane × ℝ) × Plane =>
      ENNReal.ofReal (heatKernel (s - p.1.2) (p.1.1 - p.2)) :=
    (measurable_heatKernel_uncurry.comp
      (f := fun p : (Plane × ℝ) × Plane => (s - p.1.2, p.1.1 - p.2)) (by fun_prop)).ennreal_ofReal
  have hk2 : Measurable fun p : (Plane × ℝ) × Plane => ‖N (p.1.2, p.2)‖ₑ :=
    hN.eNorm.comp (f := fun p : (Plane × ℝ) × Plane => (p.1.2, p.2)) (by fun_prop)
  have hk : Measurable fun p : (Plane × ℝ) × Plane =>
      ENNReal.ofReal (heatKernel (s - p.1.2) (p.1.1 - p.2)) * ‖N (p.1.2, p.2)‖ₑ := hk1.mul hk2
  have hH : Measurable fun p : Plane × ℝ => heatL (s - p.2) (fun y => ‖N (p.2, y)‖ₑ) p.1 :=
    hk.lintegral_prod_right'
  have hm : Measurable fun w : HPlane => gaussW c w.2 * ‖N w‖ₑ :=
    ((measurable_gaussW c).comp measurable_snd).mul hN.eNorm
  have h1 : ∀ x, φ x * duhamelMaj N (s, x) =
      ∫⁻ t in Ioo 0 s, φ x * heatL (s - t) (fun y => ‖N (t, y)‖ₑ) x := by
    intro x
    rw [duhamelMaj_eq hN, lintegral_const_mul]
    exact hH.comp (f := fun t : ℝ => (x, t)) (measurable_prodMk_left (x := x))
  have hjoint : Measurable fun p : Plane × ℝ =>
      φ p.1 * heatL (s - p.2) (fun y => ‖N (p.2, y)‖ₑ) p.1 := (hφ.comp measurable_fst).mul hH
  rw [lintegral_congr h1, lintegral_lintegral_swap hjoint.aemeasurable,
    volume_restrict_prod_univ, lintegral_prod _ hm.aemeasurable,
    ← lintegral_const_mul (M : ℝ≥0∞) hm.lintegral_prod_right']
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have hg : Measurable fun y => ‖N (t, y)‖ₑ := hN.eNorm.comp (measurable_prodMk_left (x := t))
  refine lintegral_mul_heatL_le hφ hg (measurable_gaussW c) fun y => ?_
  rw [← mul_assoc]
  exact mul_le_mul_left (h (s - t) ⟨sub_pos.2 ht.2, by linarith only [hs.2, ht.1]⟩ y) _

private lemma sliceBound_duhamelMaj {S c : ℝ} {N : HPlane → ℂ} (hN : StronglyMeasurable N) :
    SliceBound S c (∫⁻ w in slab S, gaussW c w.2 * ‖N w‖ₑ) (duhamelMaj N) := by
  intro μ _ φ M hφ h s hs
  refine (lintegral_mul_duhamelMaj_le hN μ φ M hφ h s hs).trans (mul_le_mul_right ?_ _)
  exact lintegral_mono_set (prod_mono (Ioo_subset_Ioo_right hs.2.le) Subset.rfl)

/-- The fundamental solution identity, at the point `w` of the slab or before it. -/
private lemma integral_slab_bwdHeatOp_mul {S : ℝ} {η : HPlane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ Iio S ×ˢ univ) (w : HPlane) :
    ∫ z in slab S, (if w.1 ∈ Ioo 0 z.1 then
        bwdHeatOp η z * heatKernel (z.1 - w.1) (z.2 - w.2) else 0) =
      if 0 < w.1 then η w else 0 := by
  split_ifs with hw
  swap
  · refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    simp only [Pi.zero_apply]
    exact ite_eq_right fun h => hw h.1
  obtain ⟨t, y⟩ := w
  change 0 < t at hw
  have hslab : MeasurableSet (slab S) := measurableSet_Ioo.prod MeasurableSet.univ
  have hpos : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have : (volume : Measure HPlane).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h3 := integral_heatKernel_mul_backwardHeat hη hηc t y
  rw [← h3, ← integral_indicator hslab, ← integral_indicator hpos,
    ← integral_add_left_eq_self (μ := (volume : Measure HPlane)) _ ((t, 0) : HPlane)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hv : ((t, 0) : HPlane) + v = (t + v.1, v.2) := Prod.ext rfl (zero_add _)
  simp only [hv]
  have hz : ∀ r : ℝ, S ≤ r → bwdHeatOp η (r, v.2) = 0 := fun r hr =>
    bwdHeatOp_eq_zero fun h => absurd (hηS h).1 (not_lt.2 hr)
  by_cases hv1 : 0 < v.1
  · rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Plane) from ⟨hv1, mem_univ _⟩)]
    change _ = heatKernel v.1 (v.2 - y) * bwdHeatOp η (t + v.1, v.2)
    by_cases hS' : t + v.1 < S
    · rw [indicator_of_mem (show ((t + v.1, v.2) : HPlane) ∈ slab S from
        ⟨⟨by positivity, hS'⟩, mem_univ _⟩),
        ite_eq_left (show t ∈ Ioo 0 (t + v.1) from ⟨hw, by linarith only [hv1]⟩),
        add_sub_cancel_left, mul_comm]
    · rw [indicator_of_notMem (show ((t + v.1, v.2) : HPlane) ∉ slab S from fun h => hS' h.1.2),
        hz _ (not_lt.1 hS'), mul_zero]
  · rw [indicator_of_notMem (show v ∉ Ioi (0 : ℝ) ×ˢ (univ : Set Plane) from fun h => hv1 h.1)]
    refine indicator_apply_eq_zero.2 fun _ => ite_eq_right fun h => hv1 ?_
    have := h.2
    change t < t + v.1 at this
    linarith only [this]

/-- The weak equation for the Duhamel integral. -/
private lemma integral_bwdHeatOp_smul_duhamel {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1)
    {N : HPlane → ℂ} (hN : StronglyMeasurable N)
    (hNi : ∫⁻ w in slab S, gaussW c w.2 * ‖N w‖ₑ < ⊤) {η : HPlane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ Iio S ×ˢ univ) :
    ∫ z in slab S, bwdHeatOp η z • duhamel N z = ∫ z in slab S, η z • N z := by
  have hκ := continuous_bwdHeatOp hη
  have hκc : HasCompactSupport (bwdHeatOp η) :=
    HasCompactSupport.intro hηc fun z hz => bwdHeatOp_eq_zero hz
  set F : HPlane → HPlane → ℂ := fun z w => bwdHeatOp η z • duhamelKer N z w with hF
  have hm : StronglyMeasurable (Function.uncurry F) :=
    (hκ.stronglyMeasurable.comp_measurable measurable_fst).smul (stronglyMeasurable_duhamelKer hN)
  have hint : Integrable (Function.uncurry F) ((volume.restrict (slab S)).prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hm.eNorm.aemeasurable]
    have h1 : ∀ z, ∫⁻ w, ‖Function.uncurry F (z, w)‖ₑ = ‖bwdHeatOp η z‖ₑ * duhamelMaj N z := by
      intro z
      rw [duhamelMaj, ← lintegral_const_mul' _ _ eNorm_ne_top]
      exact lintegral_congr fun w => eNorm_smul _ _
    simp only [h1]
    exact SliceBound.lintegral_eNorm_mul_lt_top hS hc hNi (measurable_duhamelMaj hN)
      (sliceBound_duhamelMaj (S := S) (c := c) hN) hκ hκc
  have h1 : ∀ᵐ z ∂(volume.restrict (slab S)),
      bwdHeatOp η z • duhamel N z = ∫ w, F z w := by
    filter_upwards [hint.prod_right_ae] with z hz
    by_cases h0 : bwdHeatOp η z = 0
    · simp only [hF, h0, zero_smul, integral_zero]
    have hz' : Integrable (duhamelKer N z) := (integrable_smul_iff h0 _).1 hz
    rw [duhamel_eq_integral_integral]
    simp only [hF]
    rw [integral_smul, Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  rw [integral_congr_ae h1, integral_integral_swap hint]
  have h2 : ∀ w, ∫ z in slab S, F z w =
      (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator (fun w => η w • N w) w := by
    intro w
    have e : ∀ z, F z w = (if w.1 ∈ Ioo 0 z.1 then
        bwdHeatOp η z * heatKernel (z.1 - w.1) (z.2 - w.2) else 0) • N w := by
      intro z
      simp only [hF, duhamelKer]
      split_ifs
      · rw [smul_smul]
      · rw [smul_zero, zero_smul]
    simp only [e]
    rw [integral_smul_const, integral_slab_bwdHeatOp_mul hη hηc hηS]
    by_cases hw : 0 < w.1
    · rw [ite_eq_left hw, indicator_of_mem (show w ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Plane) from
        ⟨hw, mem_univ _⟩)]
    · rw [ite_eq_right hw, zero_smul, indicator_of_notMem
        (show w ∉ Ioi (0 : ℝ) ×ˢ (univ : Set Plane) from fun h => hw h.1)]
  simp only [h2]
  rw [integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod MeasurableSet.univ) (prod_mono Ioo_subset_Ioi_self Subset.rfl)
    fun w hw => ?_
  have h4 : w ∉ tsupport η := fun h => hw.2 ⟨⟨hw.1.1, (hηS h).1⟩, mem_univ _⟩
  rw [image_eq_zero_of_notMem_tsupport h4, zero_smul]

/-- The Duhamel integral attains zero data in `L¹_loc`. -/
private lemma hasTrace_duhamel {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1) {N : HPlane → ℂ}
    (hN : StronglyMeasurable N) (hNi : ∫⁻ w in slab S, gaussW c w.2 * ‖N w‖ₑ < ⊤) :
    HasTrace 1 (duhamel N) 0 := by
  intro K hK
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := exists_lintegral_heatKernel_le_gauss hS hc ρ
  set f : HPlane → ℝ≥0∞ := fun w => gaussW c w.2 * ‖N w‖ₑ with hf
  have hfm : Measurable f := ((measurable_gaussW c).comp measurable_snd).mul hN.eNorm
  have hlim : Tendsto (fun s : ℝ => ∫⁻ w in Ioo 0 s ×ˢ univ, f w) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => ∫⁻ w in slab S, (Ioo 0 s ×ˢ (univ : Set Plane)).indicator f w)
        (𝓝[>] 0) (𝓝 (∫⁻ _ in slab S, 0)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence f
        (Eventually.of_forall fun s => hfm.indicator (measurableSet_Ioo.prod MeasurableSet.univ))
        (Eventually.of_forall fun s => ae_of_all _ fun w => indicator_le_self _ _ _) hNi.ne ?_
      filter_upwards [ae_restrict_mem (show MeasurableSet (slab S) from
        measurableSet_Ioo.prod MeasurableSet.univ)] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hw.1.1] with s hs
      exact (indicator_of_notMem (show w ∉ Ioo 0 s ×ˢ (univ : Set Plane) from
        fun h => lt_asymm h.1.2 hs.2) f).symm
    rw [lintegral_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    have hsub : Ioo 0 s ×ˢ (univ : Set Plane) ⊆ slab S :=
      prod_mono (Ioo_subset_Ioo_right hs.2.le) Subset.rfl
    rw [lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
      Measure.restrict_restrict_of_subset hsub]
  have hlim2 : Tendsto (fun s : ℝ => (M : ℝ≥0∞) * ∫⁻ w in Ioo 0 s ×ˢ univ, f w)
      (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hlim (a := (M : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  have h1 := lintegral_mul_duhamelMaj_le (S := S) (c := c) hN
    (volume.restrict (Metric.closedBall 0 ρ)) (fun _ => 1) M measurable_const
    (fun σ hσ y => by simpa only [one_mul, gaussW] using hM σ hσ y) s hs
  simp only [one_mul] at h1
  have hms : AEStronglyMeasurable (fun x => duhamel N (s, x) - (0 : Plane → ℂ) x)
      (volume.restrict K) := by
    simp only [Pi.zero_apply, sub_zero]
    exact ((stronglyMeasurable_duhamel hN).comp_measurable
      (measurable_prodMk_left (x := s))).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hms]
  simp only [Pi.zero_apply, sub_zero]
  exact (lintegral_mono fun x => enorm_duhamel_le hN (s, x)).trans
    ((lintegral_mono_set hρ).trans h1)

/-- The Duhamel integral only depends on the forcing almost everywhere. -/
private lemma duhamel_congr_ae {S : ℝ} {N N' : HPlane → ℂ}
    (h : N =ᵐ[volume.restrict (slab S)] N') : ∀ z ∈ slab S, duhamel N z = duhamel N' z := by
  intro z hz
  rw [slab, volume_restrict_prod_univ] at h
  have h1 := Measure.ae_ae_of_ae_prod h
  have h2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 z.1)), ∀ᵐ y, N (t, y) = N' (t, y) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hz.1.2.le) h1
  refine integral_congr_ae (h2.mono fun t ht => ?_)
  exact integral_congr_ae (ht.mono fun y hy => by simp only [hy])

/-- **The Duhamel integral solves the inhomogeneous heat equation** (existence): if `4cS < 1` and
`e^{-c|y|²} N ∈ L¹((0, S) × ℝ²)`, then `duhamel N` is a distributional solution on `[0, S) × ℝ²`
with forcing `N` and zero data, it has Gaussian growth and attains `0` in `L¹_loc`. -/
theorem isHeatSolution_duhamel {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1) {N : HPlane → ℂ}
    (hN : IntegrableOn (fun z => Real.exp (-c * ‖z.2‖ ^ 2) • N z) (slab S)) :
    IsHeatSolution S 0 N (duhamel N) ∧ GaussGrowth S (duhamel N) ∧
      HasTrace 1 (duhamel N) 0 := by
  have hslab : MeasurableSet (slab S) := measurableSet_Ioo.prod MeasurableSet.univ
  have hm0 : AEStronglyMeasurable N (volume.restrict (slab S)) := by
    have hm : Measurable fun z : HPlane => Real.exp (c * ‖z.2‖ ^ 2) := by fun_prop
    refine (hm.aestronglyMeasurable.smul hN.1).congr (ae_of_all _ fun z => ?_)
    change Real.exp (c * ‖z.2‖ ^ 2) • (Real.exp (-c * ‖z.2‖ ^ 2) • N z) = N z
    rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  set M := hm0.mk N with hMdef
  have hM : StronglyMeasurable M := hm0.stronglyMeasurable_mk
  have hae : N =ᵐ[volume.restrict (slab S)] M := hm0.ae_eq_mk
  have hMi : Integrable (fun z => Real.exp (-c * ‖z.2‖ ^ 2) • M z)
      (volume.restrict (slab S)) := hN.congr (hae.mono fun z hz => by simp only [hz])
  have hMi' := lintegral_gaussW_mul_lt_top (y := fun z : HPlane => z.2) hMi
  have heq : ∀ z ∈ slab S, duhamel N z = duhamel M z := duhamel_congr_ae hae
  have hsb := sliceBound_duhamelMaj (S := S) (c := c) hM
  have hΨ := measurable_duhamelMaj hM
  have hle : ∀ z ∈ slab S, ‖duhamel N z‖ₑ ≤ duhamelMaj M z := fun z hz => by
    rw [heq z hz]; exact enorm_duhamel_le hM z
  have htr : HasTrace 1 (duhamel N) 0 := fun K hK => by
    refine (hasTrace_duhamel hS hc hM hMi' K hK).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    refine eLpNorm_congr_ae (ae_of_all _ fun x => ?_)
    simp only [heq (s, x) ⟨hs, mem_univ _⟩]
  have hsol : LocIntegrableToZero S (duhamel N) := by
    intro T hT K hK
    have h := hsb.locIntegrableToZero hS hc hMi' hΨ (stronglyMeasurable_duhamel hM)
      (fun z _ => enorm_duhamel_le hM z) T hT K hK
    refine h.congr_fun (fun z hz => (heq z ⟨⟨hz.1.1, hz.1.2.trans hT⟩, mem_univ _⟩).symm)
      (measurableSet_Ioo.prod hK.measurableSet)
  refine ⟨⟨locallyIntegrable_zero, ?_, hsol, ?_⟩, hsb.gaussGrowth hS hc hMi' hΨ hle, htr⟩
  · intro T hT K hK
    have hsub : Ioo 0 T ×ˢ K ⊆ slab S := prod_mono (Ioo_subset_Ioo_right hT.le) (subset_univ _)
    obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
    have h := integrableOn_of_gaussW (y := fun z : HPlane => z.2) measurable_snd hN
      (measurableSet_Ioo.prod hK.measurableSet : MeasurableSet (Ioo 0 T ×ˢ K)) (ρ := ρ)
      fun a ha => mem_closedBall_zero_iff.1 (hρ ha.2)
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset hsub] at h
  · intro η hη hηc hηS
    have h1 := integral_bwdHeatOp_smul_duhamel hS hc hM hMi' hη hηc hηS
    have e1 : ∫ z in slab S, (-fderiv ℝ η z es - lap ex η z) • duhamel N z =
        ∫ z in slab S, bwdHeatOp η z • duhamel M z :=
      setIntegral_congr_fun hslab fun z hz => by rw [heq z hz]; rfl
    have e2 : ∫ z in slab S, η z • N z = ∫ z in slab S, η z • M z :=
      integral_congr_ae (hae.mono fun z hz => by simp only [hz])
    rw [e1, h1, e2]
    simp only [Pi.zero_apply, smul_zero, integral_zero, zero_add]

end Magnetic
