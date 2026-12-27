module

public import css_gwp.Magnetic.Parabolic.MaxPrincipleKernel
public import css_gwp.Magnetic.Parabolic.MaxPrincipleTest
public import css_gwp.Magnetic.ParabolicBochner
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The localised heat average of `‖Φ‖`

For `t < s` we study `f(t) = ∫ G_{s-t}(x - y) χ(y) ‖Φ(t, y)‖ dy`. The parabolic Bochner
inequality tested with `heatTest` shows that `f' ≤ (source term) + (cutoff error)` weakly, and the
`L¹_loc` trace identifies the limit of `f` as `t → 0⁺`.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace Magnetic

open Heat

/-- `∫ G_{s-t}(x - y) χ(y) ‖Φ(t, y)‖ dy`. -/
@[expose] noncomputable def heatAvg (s : ℝ) (x : Plane) (χ : Plane → ℝ) (Φ : HPlane → ℂ) (t : ℝ) :
    ℝ :=
  ∫ y, heatKernel (s - t) (x - y) * χ y * ‖Φ (t, y)‖

variable {S s : ℝ} {x : Plane} {χ : Plane → ℝ} {Φ : HPlane → ℂ}

private lemma continuousOn_kernel_slab (s : ℝ) (x : Plane) :
    ContinuousOn (fun z : ℝ × Plane => heatKernel (s - z.1) (x - z.2)) (Iio s ×ˢ univ) := by
  have h1 : Continuous (fun z : ℝ × Plane => ((s - z.1, x - z.2) : ℝ × Plane)) := by fun_prop
  refine ContinuousOn.comp (g := fun q : ℝ × Plane => heatKernel q.1 q.2)
    contDiffOn_heatKernel.continuousOn h1.continuousOn fun z hz => ?_
  exact ⟨sub_pos.2 (show z.1 < s from hz.1), mem_univ _⟩

/-- `heatAvg` is continuous on `(0, s)`. -/
theorem continuousOn_heatAvg (hsS : s ≤ S) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hΦ : ContinuousOn Φ (slab S)) : ContinuousOn (heatAvg s x χ Φ) (Ioo 0 s) := by
  refine continuousOn_integral_of_compact_support
    (f := fun t y => heatKernel (s - t) (x - y) * χ y * ‖Φ (t, y)‖) hχc.isCompact ?_ ?_
  · refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
    · exact (continuousOn_kernel_slab s x).mono (prod_mono Ioo_subset_Iio_self subset_rfl)
    · exact (hχ.comp continuous_snd).continuousOn
    · exact (hΦ.mono (prod_mono (Ioo_subset_Ioo_right hsS) subset_rfl)).norm
  · intro t y _ hy
    simp [image_eq_zero_of_notMem_tsupport hy]

/-- The weak differential inequality for `heatAvg`, with constant bounds for the source term and
for the cutoff error. -/
theorem integral_neg_deriv_mul_heatAvg_le {A : HPlane → HPlane →L[ℝ] ℝ} {θ : ℝ → ℝ} {T : ℝ}
    (hsS : s ≤ S) (hTs : T < s) (hA : ContDiffOn ℝ 1 A (slab S))
    (hΦ : ContDiffOn ℝ 2 Φ (slab S)) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ioo 0 T)
    (hθ0 : ∀ t, 0 ≤ θ t) (hθ1 : ∀ t, θ t ≤ 1)
    (hK : (∫⁻ s' in Ioo 0 s, heatL (s - s') (fun y => ‖parOp A Φ (s', y)‖ₑ) x) ≠ ⊤)
    {g : HPlane → ℝ} (hg : IntegrableOn g (Ioo 0 T ×ˢ univ))
    (hgb : ∀ z ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set Plane), ‖Φ z‖ * |heatTestErr s x χ z| ≤ g z) :
    ∫ t, -deriv θ t * heatAvg s x χ Φ t ≤
      (∫⁻ s' in Ioo 0 s, heatL (s - s') (fun y => ‖parOp A Φ (s', y)‖ₑ) x).toReal +
        ∫ z in Ioo 0 T ×ˢ univ, g z := by
  have hθs' : tsupport θ ⊆ Iio s := hθs.trans fun t ht => ht.2.trans hTs
  have hslab : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  set η := heatTest s x χ θ with hη
  have hηs : ContDiff ℝ ∞ η := contDiff_heatTest hθ hθs' hχ
  have hηc : HasCompactSupport η := hasCompactSupport_heatTest hθc hχc
  have hηΩ : tsupport η ⊆ slab S :=
    (tsupport_heatTest_subset s x χ θ).trans fun z hz =>
      ⟨⟨(hθs hz.1).1, (hθs hz.1).2.trans (hTs.trans_le hsS)⟩, mem_univ _⟩
  have hη0 : ∀ z, 0 ≤ η z := fun z => by
    rw [hη, heatTest]
    by_cases hz : z.1 < s
    · exact mul_nonneg (hθ0 _)
        (mul_nonneg (heatKernel_nonneg (sub_pos.2 hz).le _) (hχ0 _))
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hθs' h))]; simp
  have hB := parabolic_bochner hslab hA hΦ hηs hηc hηΩ hη0
  -- the source term
  have hcp : ContinuousOn (fun z => ‖parOp A Φ z‖) (slab S) :=
    (continuousOn_parOp hslab hA hΦ).norm
  have hint : Integrable fun z => ‖parOp A Φ z‖ * η z :=
    integrable_mul_of_tsupport_subset hslab hcp hηs.continuous hηc hηΩ
  have hsource : ∫ z, ‖parOp A Φ z‖ * η z ≤
      (∫⁻ s' in Ioo 0 s, heatL (s - s') (fun y => ‖parOp A Φ (s', y)‖ₑ) x).toReal := by
    have hnn : ∀ z, 0 ≤ ‖parOp A Φ z‖ * η z := fun z => mul_nonneg (norm_nonneg _) (hη0 z)
    rw [← ENNReal.ofReal_le_iff_le_toReal hK,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), Measure.volume_eq_prod,
      lintegral_prod _ (by
        rw [← Measure.volume_eq_prod]; exact hint.aemeasurable.ennreal_ofReal),
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ Ioo 0 s
    · rw [indicator_of_mem ht]
      refine lintegral_mono fun y => ?_
      have hG : 0 ≤ heatKernel (s - t) (x - y) := heatKernel_nonneg (sub_pos.2 ht.2).le _
      show _ ≤ ENNReal.ofReal (heatKernel (s - t) (x - y)) * ‖parOp A Φ (t, y)‖ₑ
      rw [← ofReal_norm (parOp A Φ (t, y)), ← ENNReal.ofReal_mul hG]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm (heatKernel _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc η (t, y) = θ t * (heatKernel (s - t) (x - y) * χ y) := rfl
        _ ≤ 1 * (heatKernel (s - t) (x - y) * 1) := by
          exact mul_le_mul (hθ1 t) (mul_le_mul_of_nonneg_left (hχ1 y) hG)
            (mul_nonneg hG (hχ0 y)) zero_le_one
        _ = heatKernel (s - t) (x - y) := by ring
    · rw [indicator_of_notMem ht]
      have h0 : θ t = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        ht ⟨(hθs h).1, (hθs h).2.trans hTs⟩
      simp [hη, heatTest, h0]
  -- the two parts of the backward heat operator
  set F : HPlane → ℝ := fun z => ‖Φ z‖ * (-fderiv ℝ η z es - lap ex η z) with hF
  set M : HPlane → ℝ :=
    fun z => -deriv θ z.1 * (heatKernel (s - z.1) (x - z.2) * χ z.2 * ‖Φ z‖) with hM
  have hFint : Integrable F :=
    integrable_mul_of_tsupport_subset hslab hΦ.continuousOn.norm (continuous_backwardHeat hηs)
      (hηc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_backwardHeat_subset η))
      ((tsupport_backwardHeat_subset η).trans hηΩ)
  have hdθs : tsupport (deriv θ) ⊆ tsupport θ :=
    closure_minimal (support_deriv_subset) (isClosed_tsupport _)
  set κ : HPlane → ℝ := heatTest s x χ (fun t => -deriv θ t) with hκ
  have hdθ : ContDiff ℝ ∞ fun t => -deriv θ t := (contDiff_infty_iff_deriv.1 hθ).2.neg
  have hdθs' : tsupport (fun t => -deriv θ t) ⊆ tsupport θ := by
    rw [show (fun t => -deriv θ t) = -deriv θ from rfl, tsupport_neg]; exact hdθs
  have hdθc : HasCompactSupport fun t => -deriv θ t :=
    hθc.of_isClosed_subset (isClosed_tsupport _) hdθs'
  have hMκ : M = fun z => ‖Φ z‖ * κ z := by
    funext z; simp only [hM, hκ, heatTest]; ring
  have hMint : Integrable M := by
    rw [hMκ]
    exact integrable_mul_of_tsupport_subset hslab hΦ.continuousOn.norm
      (contDiff_heatTest hdθ (hdθs'.trans hθs') hχ).continuous
      (hasCompactSupport_heatTest hdθc hχc)
      ((tsupport_heatTest_subset _ _ _ _).trans fun z hz =>
        ⟨⟨(hθs (hdθs' hz.1)).1, (hθs (hdθs' hz.1)).2.trans (hTs.trans_le hsS)⟩, mem_univ _⟩)
  have hMeq : ∫ z, M z = ∫ t, -deriv θ t * heatAvg s x χ Φ t := by
    rw [Measure.volume_eq_prod, integral_prod M (by rwa [← Measure.volume_eq_prod])]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hM, heatAvg]
    rw [integral_const_mul]
  have hdiff : (∫ z, M z) - (∫ z, F z) ≤ ∫ z in Ioo 0 T ×ˢ univ, g z := by
    rw [← integral_sub hMint hFint,
      ← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
    refine integral_mono (hMint.sub hFint)
      (hg.integrable_indicator (measurableSet_Ioo.prod MeasurableSet.univ)) fun z => ?_
    have hFM : M z - F z = -(‖Φ z‖ * (θ z.1 * heatTestErr s x χ z)) := by
      simp only [hF, hM, hη]
      rw [backwardHeat_heatTest hθ hθs' hχ]
      ring
    simp only [hFM]
    by_cases hz : z ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set Plane)
    · rw [indicator_of_mem hz]
      refine (neg_le_abs _).trans (le_trans ?_ (hgb z hz))
      rw [abs_mul, abs_mul, abs_norm, abs_of_nonneg (hθ0 _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (hθ1 _)) (norm_nonneg _)
    · rw [indicator_of_notMem hz]
      have h0 : θ z.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hz ⟨hθs h, mem_univ _⟩
      simp [h0]
  rw [← hMeq]
  have : ∫ z, F z ≤ ∫ z, ‖parOp A Φ z‖ * η z := hB
  linarith

/-- The cutoff error is integrable and of the size of the cutoff derivatives. -/
theorem exists_heatTestErr_bound {T : ℝ} (hsS : s ≤ S) (hTs : T < s)
    (hgrowth : ExpGrowth S Φ) (hΦ : ContinuousOn Φ (slab S)) (x : Plane) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (χ : Plane → ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ j y, |fderiv ℝ χ y (e j)| ≤ ε) →
      (∀ j y, |fderiv ℝ (fun w => fderiv ℝ χ w (e j)) y (e j)| ≤ ε) →
      ∃ g : HPlane → ℝ, IntegrableOn g (Ioo 0 T ×ˢ univ) ∧
        (∀ z ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set Plane), ‖Φ z‖ * |heatTestErr s x χ z| ≤ g z) ∧
        ∫ z in Ioo 0 T ×ˢ univ, g z ≤ D * ε := by
  obtain ⟨c₀, hc₀⟩ := hgrowth
  set c := max c₀ 0 with hc
  have hsub : Ioo (0 : ℝ) T ×ˢ (univ : Set Plane) ⊆ slab S :=
    prod_mono (Ioo_subset_Ioo_right (hTs.le.trans hsS)) subset_rfl
  set w : HPlane → ℝ := fun z => Real.exp (-c * ‖z.2‖) * ‖Φ z‖ with hw
  have hw0 : ∀ z, 0 ≤ w z := fun z => by positivity
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioo 0 T ×ˢ univ)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
    exact (by fun_prop : Continuous fun z : HPlane => Real.exp (-c * ‖z.2‖)).continuousOn.mul
      (hΦ.mono hsub).norm
  have hwi : IntegrableOn w (Ioo 0 T ×ˢ univ) := by
    refine ⟨hwm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hw0)]
    refine lt_of_le_of_lt (le_trans (lintegral_mono_set hsub) (lintegral_mono fun z => ?_)) hc₀
    rw [hw, ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
    have : c₀ * ‖z.2‖ ≤ c * ‖z.2‖ := by gcongr; exact le_max_left _ _
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_heatKernel_le_exp (α := s - T) (β := s) (c := c) (sub_pos.2 hTs)
    (le_max_right _ _) x
  set I := ∫ z in Ioo 0 T ×ˢ univ, w z with hI
  have hI0 : 0 ≤ I := integral_nonneg hw0
  refine ⟨6 * C * I, by positivity, fun χ ε hε h1 h2 => ⟨fun z => 6 * C * ε * w z,
    hwi.const_mul _, fun z hz => ?_, ?_⟩⟩
  · have ht : s - z.1 ∈ Icc (s - T) s := ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩
    obtain ⟨hG, hdG⟩ := hC _ ht z.2
    have hG0 : 0 ≤ heatKernel (s - z.1) (x - z.2) :=
      heatKernel_nonneg (by linarith [hz.1.2]) _
    set E := C * Real.exp (-c * ‖z.2‖) with hE
    have hE0 : 0 ≤ E := by positivity
    have hterm : ∀ j : Fin 2, |2 * dHeatKernel j (s - z.1) (x - z.2) * fderiv ℝ χ z.2 (e j) -
        heatKernel (s - z.1) (x - z.2) * fderiv ℝ (fun y => fderiv ℝ χ y (e j)) z.2 (e j)| ≤
        3 * (E * ε) := fun j => by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hG0, abs_two]
      have a1 : |dHeatKernel j (s - z.1) (x - z.2)| * |fderiv ℝ χ z.2 (e j)| ≤ E * ε :=
        mul_le_mul (hdG j) (h1 j _) (abs_nonneg _) hE0
      have a2 : heatKernel (s - z.1) (x - z.2) *
          |fderiv ℝ (fun y => fderiv ℝ χ y (e j)) z.2 (e j)| ≤ E * ε :=
        mul_le_mul hG (h2 j _) (abs_nonneg _) hE0
      linarith
    have herr : |heatTestErr s x χ z| ≤ 6 * (E * ε) := by
      rw [heatTestErr, Fin.sum_univ_two]
      refine (abs_add_le _ _).trans ?_
      linarith [hterm 0, hterm 1]
    refine (mul_le_mul_of_nonneg_left herr (norm_nonneg _)).trans (le_of_eq ?_)
    simp only [hw, hE]; ring
  · rw [integral_const_mul, ← hI]
    exact le_of_eq (by ring)

/-- The limit of `heatAvg` as `t → 0⁺` is at most `e^{sΔ}‖Φ₀‖`. -/
theorem le_of_frequently_le_heatAvg {Φ₀ : Plane → ℂ} (hs : 0 < s) (hsS : s ≤ S)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1) (hΦ : ContinuousOn Φ (slab S))
    (hΦ₀ : HasTrace 1 Φ Φ₀) {a R : ℝ≥0∞}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), a ≤ ENNReal.ofReal (heatAvg s x χ Φ t) + R) :
    a ≤ heatL s (fun y => ‖Φ₀ y‖ₑ) x + R := by
  set K := tsupport χ with hK
  have hKc : IsCompact K := hχc.isCompact
  set d : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun y => Φ (t, y) - Φ₀ y) 1 (volume.restrict K) with hd
  have hd0 : Tendsto d (𝓝[>] 0) (𝓝 0) := hΦ₀ K hKc
  have hratio : Tendsto (fun t : ℝ => ENNReal.ofReal (s / (s - t))) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun t : ℝ => s / (s - t)) 0 :=
      continuousAt_const.div (by fun_prop) (by simpa using hs.ne')
    have h2 := ENNReal.tendsto_ofReal (this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    simpa [hs.ne'] using h2
  have hlim : Tendsto (fun t => ENNReal.ofReal (s / (s - t)) *
      (heatL s (fun y => ‖Φ₀ y‖ₑ) x + ENNReal.ofReal s⁻¹ * d t) + R) (𝓝[>] 0)
      (𝓝 (heatL s (fun y => ‖Φ₀ y‖ₑ) x + R)) := by
    have h1 : Tendsto (fun t => heatL s (fun y => ‖Φ₀ y‖ₑ) x + ENNReal.ofReal s⁻¹ * d t)
        (𝓝[>] 0) (𝓝 (heatL s (fun y => ‖Φ₀ y‖ₑ) x + ENNReal.ofReal s⁻¹ * 0)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hd0 (Or.inr ENNReal.ofReal_ne_top))
    rw [mul_zero, add_zero] at h1
    have h2 := ENNReal.Tendsto.mul hratio (Or.inl one_ne_zero) h1 (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at h2
    exact h2.add tendsto_const_nhds
  refine ge_of_tendsto hlim ?_
  have hd1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), d t < ⊤ := hd0.eventually_lt_const ENNReal.zero_lt_top
  filter_upwards [h, hd1, Ioo_mem_nhdsGT hs] with t ht hdt hts
  refine ht.trans (add_le_add_left ?_ _)
  have htS : t ∈ Ioo 0 S := ⟨hts.1, hts.2.trans_le hsS⟩
  have hst : 0 < s - t := sub_pos.2 hts.2
  have hcΦ : Continuous fun y => Φ (t, y) :=
    hΦ.comp_continuous (by fun_prop) fun y => ⟨htS, mem_univ _⟩
  have hdm : AEStronglyMeasurable (fun y => Φ (t, y) - Φ₀ y) (volume.restrict K) := by
    by_contra hcon
    exact hdt.ne (eLpNorm_of_not_aestronglyMeasurable hcon)
  have hint : Integrable fun y => heatKernel (s - t) (x - y) * χ y * ‖Φ (t, y)‖ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (((continuous_heatKernel _).comp (continuous_const.sub continuous_id)).mul hχ).mul
        hcΦ.norm
    · exact (hχc.mul_left).mul_right
  have hnn : ∀ y, 0 ≤ heatKernel (s - t) (x - y) * χ y * ‖Φ (t, y)‖ := fun y =>
    mul_nonneg (mul_nonneg (heatKernel_nonneg hst.le _) (hχ0 y)) (norm_nonneg _)
  have hpt : ∀ y, ENNReal.ofReal (heatKernel (s - t) (x - y) * χ y * ‖Φ (t, y)‖) ≤
      ENNReal.ofReal (s / (s - t)) *
        (ENNReal.ofReal (heatKernel s (x - y)) * ‖Φ₀ y‖ₑ +
          ENNReal.ofReal s⁻¹ * K.indicator (fun y => ‖Φ (t, y) - Φ₀ y‖ₑ) y) := fun y => by
    by_cases hy : y ∈ K
    swap
    · rw [image_eq_zero_of_notMem_tsupport hy]; simp
    rw [indicator_of_mem hy]
    have hGs : 0 ≤ heatKernel s (x - y) := heatKernel_nonneg hs.le _
    have h1 : heatKernel (s - t) (x - y) * χ y ≤ s / (s - t) * heatKernel s (x - y) :=
      (mul_le_of_le_one_right (heatKernel_nonneg hst.le _) (hχ1 y)).trans
        (heatKernel_le_mul hst (by linarith [hts.1]) _)
    have h2 : ‖Φ (t, y)‖ₑ ≤ ‖Φ₀ y‖ₑ + ‖Φ (t, y) - Φ₀ y‖ₑ := by
      refine le_trans (le_of_eq ?_) (eNorm_add_le _ _)
      rw [add_sub_cancel]
    rw [ENNReal.ofReal_mul (mul_nonneg (heatKernel_nonneg hst.le _) (hχ0 y)), ofReal_norm]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h1) h2).trans ?_
    rw [ENNReal.ofReal_mul (div_nonneg hs.le hst.le), mul_assoc, mul_add]
    refine mul_le_mul_right (add_le_add_right (mul_le_mul_left ?_ _) _) _
    exact ENNReal.ofReal_le_ofReal (heatKernel_le hs _)
  rw [heatAvg, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  have hm : AEMeasurable (fun y => ENNReal.ofReal s⁻¹ *
      K.indicator (fun y => ‖Φ (t, y) - Φ₀ y‖ₑ) y) volume :=
    ((aemeasurable_indicator_iff hKc.measurableSet).2 hdm.eNorm).const_mul _
  rw [lintegral_add_right' _ hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator hKc.measurableSet]
  refine add_le_add_right (le_of_eq ?_) _
  rw [hd]
  simp only
  rw [eLpNorm_one_eq_lintegral_eNorm hdm]

end Magnetic
