module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Tension.HeatTools.Source
import css_gwp.Magnetic.HeatEquation
import css_gwp.Magnetic.ExpGrowth
import css_gwp.Magnetic.ParabolicBochner
import css_gwp.Magnetic.Heat.HeatOp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Smooth solutions of the linear heat equation

A smooth solution of `(∂_s - Δ)u = N` on the slab is a distributional solution, so that uniqueness
in Tychonoff's class identifies it with the heat propagator (if `N = 0` and `u` is bounded in
`L²_x`) or with the Duhamel integral (if the data vanish and `N ∈ L¹((0, S) × ℝ²)`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The weak form of `(∂_s - Δ)u = N` for a smooth complex solution on the slab. -/
private lemma integral_backwardHeat_smul {S : ℝ} {u N : HPlane → ℂ}
    (hu : ContDiffOn ℝ ∞ u (slab S)) (hN : ContinuousOn N (slab S))
    (heq : ∀ z ∈ slab S, fderiv ℝ u z es - lap ex u z = N z) {η : HPlane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ slab S) :
    ∫ z in slab S, (-fderiv ℝ η z es - lap ex η z) • u z = ∫ z in slab S, η z • N z := by
  set κ : HPlane → ℝ := fun z => -fderiv ℝ η z es - lap ex η z with hκdef
  have hκ : Continuous κ := continuous_backwardHeat hη
  have hκs : tsupport κ ⊆ tsupport η := tsupport_backwardHeat_subset η
  have hκc : HasCompactSupport κ :=
    HasCompactSupport.of_support_subset_isCompact hηc ((subset_tsupport κ).trans hκs)
  have hz1 : ∀ z ∉ slab S, κ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hc => hz (hηS (hκs hc))
  have hz2 : ∀ z ∉ slab S, η z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hc => hz (hηS hc)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      change κ z • u z = 0
      rw [hz1 z hz, zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hz2 z hz, zero_smul])]
  have hint : ∀ (f : HPlane → ℝ) (g : HPlane → ℂ), Continuous f → HasCompactSupport f →
      tsupport f ⊆ slab S → ContinuousOn g (slab S) → Integrable fun z => f z • g z := by
    intro f g hf hfc hfS hg
    refine Continuous.integrable_of_hasCompactSupport ?_ hfc.smul_right
    exact ContinuousOn.continuous_of_tsupport_subset (hf.continuousOn.smul hg) (isOpen_slab S)
      ((tsupport_smul_subset_left f g).trans hfS)
  have i1 : Integrable fun z => κ z • u z := hint κ u hκ hκc (hκs.trans hηS) hu.continuousOn
  have i2 : Integrable fun z => η z • N z := hint η N hη.continuous hηc hηS hN
  -- reduce to the real and imaginary parts
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (∫ z, κ z • u z) = L (∫ z, η z • N z) := by
    intro L
    have hLu : ContDiffOn ℝ 2 (fun z => L (u z)) (slab S) := by
      have h2 : ContDiffOn ℝ 2 u (slab S) := by exact_mod_cast contDiffOn_infty.1 hu 2
      exact L.contDiff.comp_contDiffOn h2
    have hd : ∀ (f : HPlane → ℂ) (z : HPlane), DifferentiableAt ℝ f z → ∀ v,
        fderiv ℝ (fun y => L (f y)) z v = L (fderiv ℝ f z v) := by
      intro f z hf v
      rw [show (fun y => L (f y)) = L ∘ f from rfl,
        (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
      rfl
    have hbox : ∀ z ∈ slab S, fderiv ℝ (fun z => L (u z)) z es - lap ex (fun z => L (u z)) z =
        L (N z) := by
      intro z hz
      have hdu : ∀ w ∈ slab S, DifferentiableAt ℝ u w := fun w hw =>
        (hu.contDiffAt ((isOpen_slab S).mem_nhds hw)).differentiableAt (by simp)
      have h1 : ∀ v, DifferentiableAt ℝ (fun y => fderiv ℝ u y v) z := fun v =>
        (((hu.contDiffAt ((isOpen_slab S).mem_nhds hz)).fderiv_right (m := ∞)
          (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
      have h2 : ∀ v, fderiv ℝ (fun y => fderiv ℝ (fun w => L (u w)) y v) z v =
          L (fderiv ℝ (fun y => fderiv ℝ u y v) z v) := by
        intro v
        have he : (fun y => fderiv ℝ (fun w => L (u w)) y v) =ᶠ[𝓝 z]
            fun y => L (fderiv ℝ u y v) := by
          filter_upwards [(isOpen_slab S).mem_nhds hz] with y hy
          exact hd u y (hdu y hy) v
        rw [he.fderiv_eq]
        exact hd _ z (h1 v) v
      rw [← heq z hz, map_sub, hd u z (hdu z hz) es]
      simp only [lap, map_sum, h2]
    have hI := integral_mul_backwardHeat (isOpen_slab S) hLu hη hηc hηS
    rw [← L.integral_comp_comm i1, ← L.integral_comp_comm i2]
    calc ∫ z, L (κ z • u z) = ∫ z, L (u z) * κ z := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [map_smul, smul_eq_mul, mul_comm]
      _ = ∫ z, (fderiv ℝ (fun z => L (u z)) z es - lap ex (fun z => L (u z)) z) * η z := hI
      _ = ∫ z, L (η z • N z) := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          by_cases hz : z ∈ slab S
          · simp only [hbox z hz, map_smul, smul_eq_mul, mul_comm]
          · simp only [hz2 z hz, mul_zero, zero_smul, map_zero]
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)

/-- A smooth solution of the heat equation on `(0, S) × ℝ²` that is bounded in `L²_x` is given by
the heat propagator. -/
theorem heat_eq_of_solution {S : ℝ} {u : HPlane → ℂ} {M : ℝ≥0∞} (hu : ContDiffOn ℝ ∞ u (slab S))
    (heq : ∀ z ∈ slab S, fderiv ℝ u z es = lap ex u z) (hM : M ≠ ⊤)
    (hb : ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => u (s, x)) 2 volume ≤ M) {r s : ℝ} (hr : 0 < r)
    (hrs : r < s) (hs : s < S) (x : Plane) : u (s, x) = heat (s - r) (fun y => u (r, y)) x := by
  have hrS : r ∈ Ioo 0 S := ⟨hr, hrs.trans hs⟩
  set T : ℝ := S - r with hT
  have hT0 : 0 < T := sub_pos.2 hrS.2
  set w : HPlane := (r, 0) with hw
  have hmem : ∀ z ∈ slab T, z + w ∈ slab S := by
    intro z hz
    have h := mem_slab.1 hz
    refine mem_slab.2 ⟨?_, ?_⟩
    · change 0 < z.1 + r
      linarith only [h.1, hr]
    · change z.1 + r < S
      linarith only [h.2, hT]
  set Φ : HPlane → ℂ := fun z => u (z + w) with hΦdef
  have hΦ : ContDiffOn ℝ ∞ Φ (slab T) :=
    hu.comp (contDiff_id.add contDiff_const).contDiffOn hmem
  set u₀ : Plane → ℂ := fun y => u (r, y) with hu₀
  have hu₀c : Continuous u₀ := continuous_slice_of_continuousOn_slab hu.continuousOn hrS
  have hu₀m : MemLp u₀ 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hb r hrS).trans_lt hM.lt_top)
  -- the heat equation for the translate
  have hΦeq : ∀ z ∈ slab T, fderiv ℝ Φ z es - lap ex Φ z = 0 := by
    intro z hz
    have h1 : ∀ y, fderiv ℝ Φ y = fderiv ℝ u (y + w) := fun y => fderiv_comp_add_right w
    have h2 : lap ex Φ z = lap ex u (z + w) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (fun y => fderiv ℝ Φ y (ex j)) = fun y => (fun q => fderiv ℝ u q (ex j)) (y + w)
          from funext fun y => by rw [h1],
        fderiv_comp_add_right (f := fun q => fderiv ℝ u q (ex j)) w]
    rw [h1, h2, heq _ (hmem z hz), sub_self]
  have htr : HasTrace 1 Φ u₀ := by
    intro K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    set V : ℝ≥0∞ := (volume.restrict K) univ ^ ((1 : ℝ≥0∞).toReal⁻¹) with hV
    have hVt : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by simp) (measure_ne_top _ _)
    have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K, ‖Φ (t, y) - u₀ y‖ < ε := by
      intro ε hε
      refine hK.eventually_forall_of_forall_eventually
        (P := fun t y => ‖Φ (t, y) - u₀ y‖ < ε) fun y _ => ?_
      have hc : ContinuousAt u (r, y) :=
        hu.continuousOn.continuousAt ((isOpen_slab S).mem_nhds (mem_slab.2 hrS))
      have h1 : ContinuousAt (fun q : ℝ × Plane => u (q + w)) (0, y) := by
        refine ContinuousAt.comp ?_ (continuous_id.add continuous_const :
          Continuous fun q : HPlane => q + w).continuousAt
        rwa [show ((0, y) : HPlane) + w = (r, y) by simp [hw]]
      have h2 : ContinuousAt (fun q : ℝ × Plane => u (r, q.2)) (0, y) :=
        hc.comp (f := fun q : ℝ × Plane => (r, q.2))
          (continuous_const.prodMk continuous_snd).continuousAt
      have h3 := (h1.sub h2).norm
      refine h3.eventually_lt_const ?_
      simpa [hw] using hε
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ V * ENNReal.ofReal δ ≤ ε := by
      have h1 : Tendsto (fun δ : ℝ => V * ENNReal.ofReal δ) (𝓝 0) (𝓝 (V * ENNReal.ofReal 0)) :=
        ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal tendsto_id) (Or.inr hVt)
      rw [ENNReal.ofReal_zero, mul_zero] at h1
      obtain ⟨δ, hδ, hδ0⟩ := ((h1.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually_le_const
        hε |>.and self_mem_nhdsWithin).exists
      exact ⟨δ, hδ0, hδ⟩
    filter_upwards [(hunif δ hδ0).filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT hT0]
      with t ht htT
    have htS : t + r ∈ Ioo 0 S := by
      have := mem_slab.1 (hmem (t, 0) (mem_slab.2 htT))
      simpa [hw] using this
    have hm : AEStronglyMeasurable (fun y => Φ (t, y) - u₀ y) (volume.restrict K) := by
      have h1 : Continuous fun y => Φ (t, y) := by
        have := continuous_slice_of_continuousOn_slab hΦ.continuousOn htT
        exact this
      exact (h1.sub hu₀c).aestronglyMeasurable
    refine (eLpNorm_le_of_ae_bound (C := δ) hm ?_).trans hδ
    exact ae_restrict_of_forall_mem hK.measurableSet fun y hy => (ht y hy).le
  have hΦsol : IsHeatSolution T u₀ 0 Φ := by
    refine isHeatSolution_of_hasTrace (hu₀c.locallyIntegrable) (fun _ _ _ _ => integrableOn_zero)
      (hΦ.continuousOn.locallyIntegrableOn (measurableSet_slab T))
      (fun η hη hηc hηS => ?_) htr
    exact integral_backwardHeat_smul hΦ continuousOn_const hΦeq hη hηc hηS
  have hΦg : GaussGrowth T Φ := by
    refine ExpGrowth.gaussGrowth (expGrowth_of_eLpNorm one_le_two
      (aestronglyMeasurable_of_continuousOn_slab hΦ.continuousOn) ?_)
    have h1 : ∀ t ∈ Ioo 0 T, eLpNorm (fun y => Φ (t, y)) 2 volume ≤ M := by
      intro t ht
      have h2 : t + r ∈ Ioo 0 S := by
        have := mem_slab.1 (hmem (t, 0) (mem_slab.2 ht))
        simpa [hw] using this
      have h3 : (fun y => Φ (t, y)) = fun y => u (t + r, y) := by
        funext y
        simp [hΦdef, hw]
      rw [h3]
      exact hb _ h2
    refine (setLIntegral_mono' measurableSet_Ioo h1).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top hM.lt_top measure_Ioo_lt_top
  set c : ℝ := 1 / (8 * T) with hc
  have hc0 : 0 < c := by positivity
  have hcS : 4 * c * T < 1 := by
    have : 4 * c * T = 1 / 2 := by
      rw [hc]; field_simp; norm_num
    rw [this]; norm_num
  have h0 : Integrable fun y : Plane => Real.exp (-c * ‖y‖ ^ 2) • u₀ y := by
    have h1 : ∀ b : ℝ, 0 < b → Integrable fun y : Plane => Real.exp (-b * ‖y‖ ^ 2) := by
      intro b hb0
      have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Plane) (b := b)
        (by simpa using hb0) 0 0
      refine this.norm.congr (Eventually.of_forall fun x => ?_)
      change ‖Complex.exp _‖ = _
      rw [Complex.norm_exp]
      congr 1
      simp [← Complex.ofReal_pow]
    have h2 : MemLp (fun y : Plane => Real.exp (-c * ‖y‖ ^ 2)) 2 volume := by
      have hm : AEStronglyMeasurable (fun y : Plane => Real.exp (-c * ‖y‖ ^ 2)) volume :=
        (by fun_prop : Continuous fun y : Plane => Real.exp (-c * ‖y‖ ^ 2)).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq hm]
      refine (h1 (2 * c) (by positivity)).congr (Eventually.of_forall fun y => ?_)
      change _ = Real.exp (-c * ‖y‖ ^ 2) ^ 2
      rw [← Real.exp_natCast_mul]
      push_cast
      ring_nf
    exact memLp_one_iff_integrable.1 (MemLp.smul (r := 1) h2 hu₀m)
  obtain ⟨hH, hHg, -⟩ := isHeatSolution_heat hT0 hcS h0
  have hae := hΦsol.unique hH hΦg hHg
  have hcont : ContinuousOn (fun z : HPlane => heat z.1 u₀ z.2) (slab T) :=
    (Heat.contDiffOn_heat (Heat.heatAdm_of_memLp one_le_two hu₀m)).continuousOn.mono
      (prod_mono Ioo_subset_Ioi_self Subset.rfl)
  have hz : ((s - r, x) : HPlane) ∈ slab T :=
    mem_slab.2 ⟨sub_pos.2 hrs, by change s - r < S - r; linarith only [hs]⟩
  have h := Measure.eqOn_open_of_ae_eq hae (isOpen_slab T) hΦ.continuousOn hcont hz
  have h1 : Φ (s - r, x) = u (s, x) := by simp [hΦdef, hw]
  rwa [h1] at h

/-- Duhamel's formula for a smooth solution in `L¹_s L²_x` with zero data and a source in
`L¹((0, S) × ℝ²)`. -/
theorem eq_duhamel_of_solution {S : ℝ} {u N : HPlane → ℂ}
    (hu : ContDiffOn ℝ ∞ u (slab S)) (hN : ContDiffOn ℝ ∞ N (slab S))
    (heq : ∀ z ∈ slab S, fderiv ℝ u z es - lap ex u z = N z)
    (hb : ∫⁻ s in Ioo 0 S, eLpNorm (fun x : Plane => u (s, x)) 2 volume < ⊤)
    (htr : HasTrace 2 u 0)
    (hNi : ∫⁻ s in Ioo 0 S, eLpNorm (fun x : Plane => N (s, x)) 1 volume < ⊤)
    {z : HPlane} (hz : z ∈ slab S) : u z = duhamel N z := by
  have hzS := mem_slab.1 hz
  have hS : 0 < S := hzS.1.trans hzS.2
  have hNc := hN.continuousOn
  -- the source is integrable on the slab
  have hNint : IntegrableOn N (slab S) := by
    have hm : AEStronglyMeasurable N (volume.restrict (slab S) : Measure HPlane) :=
      aestronglyMeasurable_of_continuousOn_slab hNc
    refine ⟨hm, ?_⟩
    change ∫⁻ z, ‖N z‖ₑ ∂(volume.restrict (slab S)) < ⊤
    rw [volume_restrict_slab] at hm ⊢
    rw [lintegral_prod _ hm.eNorm]
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_) hNi
    exact (eLpNorm_one_eq_lintegral_eNorm
      (continuous_slice_of_continuousOn_slab hNc hs).aestronglyMeasurable).symm
  set c : ℝ := 1 / (8 * S) with hc
  have hc0 : 0 < c := by positivity
  have hcS : 4 * c * S < 1 := by
    have : 4 * c * S = 1 / 2 := by
      rw [hc]; field_simp; norm_num
    rw [this]; norm_num
  have hNw : IntegrableOn (fun w => Real.exp (-c * ‖w.2‖ ^ 2) • N w) (slab S) := by
    have hm : AEStronglyMeasurable (fun w : HPlane => Real.exp (-c * ‖w.2‖ ^ 2))
        (volume.restrict (slab S)) :=
      (by fun_prop : Continuous fun w : HPlane => Real.exp (-c * ‖w.2‖ ^ 2)).aestronglyMeasurable
    refine Integrable.mono hNint (hm.smul hNint.1) (Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc0.le) (sq_nonneg _)
  have htr1 : HasTrace 1 u 0 := by
    intro K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have hVt : (volume.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    have h1 := ENNReal.Tendsto.mul_const (htr K hK) (Or.inr hVt)
    rw [zero_mul] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    refine eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two ?_
    exact ((continuous_slice_of_continuousOn_slab hu.continuousOn hs).sub
      continuous_const).aestronglyMeasurable
  have husol : IsHeatSolution S 0 N u := by
    refine isHeatSolution_of_hasTrace locallyIntegrable_zero ?_
      (hu.continuousOn.locallyIntegrableOn (measurableSet_slab S))
      (fun η hη hηc hηS => integral_backwardHeat_smul hu hNc heq hη hηc hηS) htr1
    intro T hT K _
    exact hNint.mono_set fun w hw => ⟨⟨hw.1.1, hw.1.2.trans hT⟩, mem_univ _⟩
  have hug : GaussGrowth S u :=
    ExpGrowth.gaussGrowth (expGrowth_of_eLpNorm one_le_two
      (aestronglyMeasurable_of_continuousOn_slab hu.continuousOn) hb)
  obtain ⟨hD, hDg, -⟩ := isHeatSolution_duhamel hS hcS hNw
  have hae := husol.unique hD hug hDg
  exact Measure.eqOn_open_of_ae_eq hae (isOpen_slab S) hu.continuousOn
    (duhamel_of_integrable_source hNc hNi).2.2 hz

end Magnetic
