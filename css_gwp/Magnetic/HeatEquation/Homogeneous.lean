module

public import css_gwp.Magnetic.HeatEquation.Slices
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The heat flow as a distributional solution of the heat equation

If `4cS < 1` and `e^{-c|y|²} Φ₀ ∈ L¹(ℝ²)`, then `(s, x) ↦ e^{sΔ}Φ₀(x)` solves `(∂_s - Δ)Φ = 0` on
`[0, S) × ℝ²` with data `Φ₀`, satisfies Tychonoff's growth condition, and attains `Φ₀` in
`L¹_loc`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

/-! ### The homogeneous solution -/

/-- `(s, x) ↦ e^{sΔ} f(x)` is strongly measurable. -/
theorem stronglyMeasurable_heat_uncurry {f : Plane → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun z : HPlane => heat z.1 f z.2 := by
  have hk : Measurable fun p : HPlane × Plane => heatKernel p.1.1 (p.1.2 - p.2) :=
    measurable_heatKernel_uncurry.comp (f := fun p : HPlane × Plane => (p.1.1, p.1.2 - p.2))
      (by fun_prop)
  exact StronglyMeasurable.integral_prod_right' (ν := volume)
    (f := fun p : HPlane × Plane => heatKernel p.1.1 (p.1.2 - p.2) • f p.2)
    (hk.stronglyMeasurable.smul (hf.comp_measurable measurable_snd))

private lemma measurable_heatL_integrand {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : HPlane × Plane =>
      ENNReal.ofReal (heatKernel p.1.1 (p.1.2 - p.2)) * g p.2 :=
  ((measurable_heatKernel_uncurry.comp (f := fun p : HPlane × Plane => (p.1.1, p.1.2 - p.2))
    (by fun_prop)).ennreal_ofReal).mul (hg.comp measurable_snd)

/-- `(s, x) ↦ e^{sΔ} g(x)`, `g ≥ 0`, is measurable. -/
theorem measurable_heatL_uncurry {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun z : HPlane => heatL z.1 g z.2 :=
  (measurable_heatL_integrand hg).lintegral_prod_right'

/-- The heat flow of a weighted integrable function satisfies `SliceBound`. -/
theorem sliceBound_heatL {S c : ℝ} {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    SliceBound S c (∫⁻ y, gaussW c y * g y) (fun z => heatL z.1 g z.2) := by
  intro μ _ φ M hφ h s hs
  refine lintegral_mul_heatL_le hφ hg (measurable_gaussW c) fun y => ?_
  rw [← mul_assoc]
  exact mul_le_mul_left (h s ⟨hs.1, hs.2.le⟩ y) _

/-- The weak equation for the heat flow. -/
theorem integral_bwdHeatOp_smul_heat {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1) {f : Plane → ℂ}
    (hf : StronglyMeasurable f) (hfi : ∫⁻ y, gaussW c y * ‖f y‖ₑ < ⊤) {η : HPlane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ Iio S ×ˢ univ) :
    ∫ z in slab S, bwdHeatOp η z • heat z.1 f z.2 = ∫ x, η (0, x) • f x := by
  have hκ := continuous_bwdHeatOp hη
  have hκc : HasCompactSupport (bwdHeatOp η) :=
    HasCompactSupport.intro hηc fun z hz => bwdHeatOp_eq_zero hz
  set F : HPlane → Plane → ℂ := fun z y =>
    (bwdHeatOp η z * heatKernel z.1 (z.2 - y)) • f y with hF
  have hint : Integrable (Function.uncurry F) ((volume.restrict (slab S)).prod volume) := by
    have hm : StronglyMeasurable (Function.uncurry F) := by
      have hk : Measurable fun p : HPlane × Plane => heatKernel p.1.1 (p.1.2 - p.2) :=
        measurable_heatKernel_uncurry.comp
          (f := fun p : HPlane × Plane => (p.1.1, p.1.2 - p.2)) (by fun_prop)
      exact ((hκ.measurable.comp measurable_fst).mul hk).stronglyMeasurable.smul
        (hf.comp_measurable measurable_snd)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hm.eNorm.aemeasurable]
    have h1 : ∀ᵐ z ∂(volume.restrict (slab S)), ∫⁻ y, ‖Function.uncurry F (z, y)‖ₑ
        = ‖bwdHeatOp η z‖ₑ * heatL z.1 (fun y => ‖f y‖ₑ) z.2 := by
      filter_upwards [ae_restrict_mem (show MeasurableSet (slab S) from
        measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
      rw [heatL, ← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_congr fun y => ?_
      simp only [Function.uncurry, hF]
      rw [eNorm_smul, eNorm_mul, Real.eNorm_of_nonneg (heatKernel_nonneg hz.1.1.le _), mul_assoc]
    rw [lintegral_congr_ae h1]
    exact (sliceBound_heatL (S := S) (c := c) hf.eNorm).lintegral_eNorm_mul_lt_top hS hc hfi
      (measurable_heatL_uncurry hf.eNorm) hκ hκc
  have h1 : ∀ z, bwdHeatOp η z • heat z.1 f z.2 = ∫ y, F z y := fun z => by
    rw [heat, ← integral_smul]
    simp only [hF, smul_smul]
  simp only [h1]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h2 : ∫ z in slab S, heatKernel z.1 (z.2 - y) * bwdHeatOp η z = η (0, y) := by
    have h3 := integral_heatKernel_mul_backwardHeat hη hηc 0 y
    simp only [zero_add, Prod.mk.eta] at h3
    rw [← h3]
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi.prod MeasurableSet.univ)
      (prod_mono Ioo_subset_Ioi_self Subset.rfl) fun z hz => ?_
    have h4 : z ∉ tsupport η := fun h => hz.2 ⟨⟨hz.1.1, (hηS h).1⟩, mem_univ _⟩
    change heatKernel z.1 (z.2 - y) * bwdHeatOp η z = 0
    rw [bwdHeatOp_eq_zero h4, mul_zero]
  change ∫ z in slab S, F z y = η (0, y) • f y
  rw [← h2, ← integral_smul_const]
  simp only [hF, mul_comm]

/-! ### The initial trace -/

/-- For `h` continuous with compact support, `e^{sΔ}h → h` uniformly. -/
theorem exists_forall_norm_heat_sub_le {h : Plane → ℂ} (hh : Continuous h)
    (hhc : HasCompactSupport h) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 < s → ∀ x, ‖heat s h x - h x‖ ≤ ε + C * Real.sqrt s := by
  obtain ⟨M, hM⟩ := hh.bounded_above_of_compact_support hhc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (hhc.uniformContinuous_of_continuous hh) ε hε
  set C : ℝ := 2 * M / δ with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C * 4, by positivity, fun s hs x => ?_⟩
  have hmod : ∀ z : Plane, ‖h (x - z) - h x‖ ≤ ε + C * ‖z‖ := by
    intro z
    rcases lt_or_ge ‖z‖ δ with hz | hz
    · have h1 : dist (x - z) x < δ := by rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have h2 := hu h1
      rw [dist_eq_norm] at h2
      have h3 : 0 ≤ C * ‖z‖ := by positivity
      linarith only [h2, h3]
    · have h1 : ‖h (x - z) - h x‖ ≤ 2 * M := by
        refine (norm_sub_le _ _).trans ?_
        linarith only [hM (x - z), hM x]
      have h2 : C * δ ≤ C * ‖z‖ := mul_le_mul_of_nonneg_left hz hC0
      have h3 : C * δ = 2 * M := by rw [hC]; field_simp
      linarith only [h1, h2, h3, hε]
  have hi1 : Integrable (fun z => heatKernel s z • h (x - z)) := by
    refine (integrable_heatKernel hs).smul_of_top_left ?_
    exact memLp_top_of_bound (hh.comp (continuous_const.sub continuous_id)).aestronglyMeasurable M
      (ae_of_all _ fun z => hM _)
  have hi2 : Integrable (fun z => heatKernel s z • h x) := (integrable_heatKernel hs).smul_const _
  have h1 : heat s h x = ∫ z, heatKernel s z • h (x - z) := by
    rw [heat, ← integral_sub_left_eq_self (fun z => heatKernel s z • h (x - z)) volume x]
    simp only [sub_sub_cancel]
  have h2 : h x = ∫ z, heatKernel s z • h x := by
    rw [integral_smul_const, integral_heatKernel hs, one_smul]
  have h3 : heat s h x - h x = ∫ z, heatKernel s z • (h (x - z) - h x) := by
    simp only [smul_sub]
    rw [integral_sub hi1 hi2, ← h1, ← h2]
  have hi3 : Integrable (fun z => ε * heatKernel s z) := (integrable_heatKernel hs).const_mul ε
  have hi4 : Integrable (fun z => C * (‖z‖ * heatKernel s z)) :=
    (integrable_norm_mul_heatKernel hs).const_mul C
  rw [h3]
  refine (norm_integral_le_of_norm_le (g := fun z => ε * heatKernel s z +
    C * (‖z‖ * heatKernel s z)) (hi3.add hi4) (ae_of_all _ fun z => ?_)).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg hs.le _)]
    refine (mul_le_mul_of_nonneg_left (hmod z) (heatKernel_nonneg hs.le _)).trans_eq ?_
    ring
  · rw [integral_add hi3 hi4, integral_const_mul, integral_const_mul, integral_heatKernel hs,
      mul_one, mul_assoc]
    gcongr
    exact integral_norm_mul_heatKernel_le hs

/-- `e^{sΔ}g → g` in `L¹(K)` for `g ∈ L¹(ℝ²)`. -/
theorem tendsto_lintegral_heat_sub_of_integrable {g : Plane → ℂ} (hg : Integrable g)
    {K : Set Plane} (hK : IsCompact K) :
    Tendsto (fun s : ℝ => ∫⁻ x in K, ‖heat s g x - g x‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 3 + volume K)
    (ENNReal.add_ne_top.2 ⟨by simp, hK.measure_lt_top.ne⟩) hε.ne'
  have hδ' : (δ : ℝ≥0∞) ≠ 0 := by simpa using hδ.ne'
  have hgm : MemLp g 1 volume := memLp_one_iff_integrable.2 hg
  obtain ⟨h, hhc, hle, hh, hhm⟩ :=
    MemLp.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top hgm hδ'
  obtain ⟨C, hC0, hC⟩ := exists_forall_norm_heat_sub_le hh hhc
    (show (0 : ℝ) < δ / 2 by have : (0 : ℝ) < δ := hδ; linarith only [this])
  have hlim : Tendsto (fun s : ℝ => C * Real.sqrt s) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ => C * Real.sqrt s := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h2
  have hδ2 : (0 : ℝ) < δ / 2 := by have : (0 : ℝ) < δ := hδ; linarith only [this]
  filter_upwards [hlim.eventually_le_const hδ2, self_mem_nhdsWithin] with s hs hs0
  have hs0 : 0 < s := hs0
  have hd : MemLp (g - h) 1 volume := hgm.sub hhm
  have hsub : ∀ x, heat s (g - h) x = heat s g x - heat s h x := fun x =>
    heat_sub (heatAdm_of_memLp le_rfl hgm)
      (heatAdm_of_memLp le_rfl hhm) hs0 x
  have hpt : ∀ x, ‖heat s g x - g x‖ₑ ≤
      ‖heat s (g - h) x‖ₑ + (δ : ℝ≥0∞) + ‖(g - h) x‖ₑ := by
    intro x
    have e1 : heat s g x - g x = heat s (g - h) x + (heat s h x - h x) - (g - h) x := by
      rw [hsub, Pi.sub_apply]; abel
    have e2 : ‖heat s h x - h x‖ₑ ≤ (δ : ℝ≥0∞) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ((hC s hs0 x).trans ?_)
      linarith only [hs]
    rw [e1]
    refine eNorm_sub_le.trans (add_le_add ?_ le_rfl)
    exact (eNorm_add_le _ _).trans (add_le_add le_rfl e2)
  have h1 : ∫⁻ x, ‖heat s (g - h) x‖ₑ ≤ δ := by
    have hm : AEStronglyMeasurable (heat s (g - h)) volume :=
      (continuous_heat (heatAdm_of_memLp le_rfl hd) hs0).aestronglyMeasurable
    rw [← eLpNorm_one_eq_lintegral_eNorm hm]
    exact (eLpNorm_heat_le_self hd.aestronglyMeasurable hs0 le_rfl).trans hle
  have h2 : ∫⁻ x, ‖(g - h) x‖ₑ ≤ δ := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable]; exact hle
  have hm : AEMeasurable (fun x => ‖(g - h) x‖ₑ) (volume.restrict K) := hd.aestronglyMeasurable.eNorm.restrict
  calc ∫⁻ x in K, ‖heat s g x - g x‖ₑ
      ≤ ∫⁻ x in K, (‖heat s (g - h) x‖ₑ + (δ : ℝ≥0∞) + ‖(g - h) x‖ₑ) := lintegral_mono hpt
    _ = (∫⁻ x in K, ‖heat s (g - h) x‖ₑ) + δ * volume K + ∫⁻ x in K, ‖(g - h) x‖ₑ := by
        rw [lintegral_add_right' _ hm, lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ δ + δ * volume K + δ :=
        add_le_add (add_le_add ((setLIntegral_le_lintegral _ _).trans h1) le_rfl)
          ((setLIntegral_le_lintegral _ _).trans h2)
    _ = δ * (2 + volume K) := by ring
    _ ≤ δ * (3 + volume K) := by gcongr; norm_num
    _ ≤ ε := hδε.le

/-- The part of the data far from `K` does not contribute to the trace on `K`. -/
theorem tendsto_lintegral_heatL_far {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1)
    {g : Plane → ℝ≥0∞} (hg : Measurable g) (hgi : ∫⁻ y, gaussW c y * g y < ⊤) {ρ : ℝ}
    (hfar : ∀ y : Plane, ‖y‖ ≤ ρ + 1 → g y = 0) :
    Tendsto (fun s : ℝ => ∫⁻ x in Metric.closedBall 0 ρ, heatL s g x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_lintegral_heatKernel_le_gauss hS hc ρ
  have hb : ∀ s ∈ Ioo (0 : ℝ) (S / 2), ∫⁻ x in Metric.closedBall 0 ρ, heatL s g x ≤
      (Real.toNNReal (2 * Real.exp (-1 / (8 * s))) * K : ℝ≥0) * ∫⁻ y, gaussW c y * g y := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have h1 := lintegral_mul_heatL_le (μ := volume.restrict (Metric.closedBall 0 ρ))
      (φ := fun _ => 1) (g := g) (W := gaussW c) measurable_const hg (measurable_gaussW c)
      (M := Real.toNNReal (2 * Real.exp (-1 / (8 * s))) * K) (σ := s) fun y => ?_
    · simpa only [one_mul] using h1
    by_cases hy : ‖y‖ ≤ ρ + 1
    · simp [hfar y hy]
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    simp only [one_mul]
    have hpt : ∀ x ∈ Metric.closedBall (0 : Plane) ρ, ENNReal.ofReal (heatKernel s (x - y)) ≤
        ENNReal.ofReal (2 * Real.exp (-1 / (8 * s))) *
          ENNReal.ofReal (heatKernel (2 * s) (x - y)) := by
      intro x hx
      rw [mem_closedBall_zero_iff] at hx
      have hd : 1 ≤ ‖x - y‖ := by
        have h := norm_le_norm_add_norm_sub x y
        linarith only [h, hx, not_le.1 hy]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [heatKernel_two_mul]
      unfold heatKernel
      have e1 : -(‖x - y‖ ^ 2) / (4 * s)
          = -(‖x - y‖ ^ 2) / (8 * s) + -(‖x - y‖ ^ 2) / (8 * s) := by ring
      have e2 : Real.exp (-(‖x - y‖ ^ 2) / (8 * s)) ≤ Real.exp (-1 / (8 * s)) := by
        rw [Real.exp_le_exp]
        gcongr
        exact one_le_pow₀ hd
      have e3 : (4 * Real.pi * s)⁻¹ = 2 * (8 * Real.pi * s)⁻¹ := by
        field_simp
        ring
      rw [e1, Real.exp_add, e3]
      have h := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 2 * (8 * Real.pi * s)⁻¹ *
        Real.exp (-(‖x - y‖ ^ 2) / (8 * s)) by positivity)
      refine le_of_eq_of_le ?_ (h.trans_eq ?_) <;> ring
    refine (setLIntegral_mono' measurableSet_closedBall hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hK (2 * s) ⟨by positivity, by linarith only [hs.2]⟩ y) _
  have hlim : Tendsto (fun s : ℝ => Real.exp (-1 / (8 * s))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (1 / 8) * s⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun s => ?_
    simp only [Function.comp]
    congr 1
    ring
  have hlim2 : Tendsto (fun s : ℝ =>
      ((Real.toNNReal (2 * Real.exp (-1 / (8 * s))) * K : ℝ≥0) : ℝ≥0∞) *
        ∫⁻ y, gaussW c y * g y) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.toNNReal (2 * Real.exp (-1 / (8 * s))) * K)
        (𝓝[>] 0) (𝓝 0) := by
      have h2 := (tendsto_real_toNNReal (hlim.const_mul 2)).mul_const K
      simpa using h2
    have h3 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 h1)
      (b := ∫⁻ y, gaussW c y * g y) (Or.inr hgi.ne)
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < S / 2 by positivity)] with s hs
  exact hb s hs

/-- The heat flow attains its weighted integrable data in `L¹_loc`. -/
theorem hasTrace_heat {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1) {f : Plane → ℂ}
    (hf : StronglyMeasurable f) (hfi : Integrable fun y => Real.exp (-c * ‖y‖ ^ 2) • f y) :
    HasTrace 1 (fun z => heat z.1 f z.2) f := by
  intro K hK
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
  set B : Set Plane := Metric.closedBall 0 (ρ + 1) with hB
  set f1 : Plane → ℂ := B.indicator f with hf1
  set f2 : Plane → ℂ := Bᶜ.indicator f with hf2
  have hf1i : Integrable f1 := (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_of_gaussW (y := fun y : Plane => y) measurable_id hfi
      measurableSet_closedBall fun a ha => mem_closedBall_zero_iff.1 ha)
  have hf2m : StronglyMeasurable f2 := hf.indicator measurableSet_closedBall.compl
  have hfi' := lintegral_gaussW_mul_lt_top (y := fun y : Plane => y) hfi
  have hf2i : ∫⁻ y, gaussW c y * ‖f2 y‖ₑ < ⊤ :=
    (lintegral_mono fun y => mul_le_mul_right (eNorm_indicator_le_eNorm_self _ _) _).trans_lt hfi'
  have h1 := tendsto_lintegral_heat_sub_of_integrable hf1i hK
  have h2 := tendsto_lintegral_heatL_far hS hc hf2m.eNorm hf2i (ρ := ρ) fun y hy => by
    rw [hf2, indicator_of_notMem (show y ∉ Bᶜ from
      fun h => h (mem_closedBall_zero_iff.2 hy)), eNorm_zero]
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h12
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  have hfin : ∀ᵐ x ∂(volume.restrict K), heatL s (fun y => ‖f y‖ₑ) x < ⊤ := by
    have h3 := sliceBound_heatL (S := S) (c := c) hf.eNorm
    obtain ⟨M, hM⟩ := exists_lintegral_heatKernel_le_gauss hS hc ρ
    have h4 := h3 (volume.restrict (Metric.closedBall 0 ρ)) (fun _ => 1) M measurable_const
      (fun σ hσ y => by simpa only [one_mul, gaussW] using hM σ hσ y) s hs
    simp only [one_mul] at h4
    have hm : Measurable (heatL s fun y => ‖f y‖ₑ) :=
      (measurable_heatL_uncurry hf.eNorm).comp (f := fun x : Plane => (s, x))
        (measurable_prodMk_left (x := s))
    exact ae_restrict_of_ae_restrict_of_subset hρ (ae_lt_top hm
      (h4.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfi')).ne)
  have hpt : ∀ᵐ x ∂(volume.restrict K), ‖heat s f x - f x‖ₑ ≤
      ‖heat s f1 x - f1 x‖ₑ + heatL s (fun y => ‖f2 y‖ₑ) x := by
    filter_upwards [hfin, ae_restrict_mem hK.measurableSet] with x hx hxK
    have hk : Continuous fun y => heatKernel s (x - y) :=
      (continuous_heatKernel s).comp (continuous_const.sub continuous_id)
    have hint : Integrable (fun y => heatKernel s (x - y) • f y) := by
      refine ⟨hk.aestronglyMeasurable.smul hf.aestronglyMeasurable, ?_⟩
      refine lt_of_eq_of_lt (lintegral_congr fun y => ?_) hx
      rw [eNorm_smul, Real.eNorm_of_nonneg (heatKernel_nonneg hs.1.le _)]
    have hsplit : heat s f x = heat s f1 x + heat s f2 x := by
      have e1 : (fun y => heatKernel s (x - y) • f1 y)
          = B.indicator (fun y => heatKernel s (x - y) • f y) := by
        funext y; exact (indicator_smul_apply B (fun y => heatKernel s (x - y)) f y).symm
      have e2 : (fun y => heatKernel s (x - y) • f2 y)
          = Bᶜ.indicator (fun y => heatKernel s (x - y) • f y) := by
        funext y; exact (indicator_smul_apply Bᶜ (fun y => heatKernel s (x - y)) f y).symm
      unfold heat
      rw [e1, e2, integral_indicator measurableSet_closedBall,
        integral_indicator measurableSet_closedBall.compl,
        integral_add_compl measurableSet_closedBall hint]
    have hx1 : f1 x = f x := indicator_of_mem (show x ∈ B from
      Metric.closedBall_subset_closedBall (by linarith only) (hρ hxK)) _
    have e3 : heat s f x - f x = (heat s f1 x - f1 x) + heat s f2 x := by
      rw [hsplit, hx1]; abel
    rw [e3]
    exact (eNorm_add_le _ _).trans (add_le_add le_rfl (enorm_heat_le s hs.1.le f2 x))
  have hms : AEStronglyMeasurable (fun x => heat s f x - f x) (volume.restrict K) :=
    (((stronglyMeasurable_heat_uncurry hf).comp_measurable
      (measurable_prodMk_left (x := s))).sub hf).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hms]
  refine (lintegral_mono_ae hpt).trans ?_
  have hm : Measurable (heatL s fun y => ‖f2 y‖ₑ) :=
    (measurable_heatL_uncurry hf2m.eNorm).comp (f := fun x : Plane => (s, x))
      (measurable_prodMk_left (x := s))
  rw [lintegral_add_right _ hm]
  exact add_le_add le_rfl (lintegral_mono_set hρ)

/-- The heat flow of data integrable against a Gaussian weight is measurable in `(s, x)`. -/
theorem stronglyMeasurable_heat_of_gaussW {c : ℝ} {Φ₀ : Plane → ℂ}
    (h₀ : Integrable fun y => Real.exp (-c * ‖y‖ ^ 2) • Φ₀ y) :
    AEStronglyMeasurable Φ₀ volume ∧
      StronglyMeasurable fun z : HPlane => heat z.1 Φ₀ z.2 := by
  have hm0 : AEStronglyMeasurable Φ₀ volume := by
    have hm : Measurable fun y : Plane => Real.exp (c * ‖y‖ ^ 2) := by fun_prop
    refine (hm.aestronglyMeasurable.smul h₀.1).congr (ae_of_all _ fun y => ?_)
    change Real.exp (c * ‖y‖ ^ 2) • (Real.exp (-c * ‖y‖ ^ 2) • Φ₀ y) = Φ₀ y
    rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  refine ⟨hm0, ?_⟩
  have hheat : (fun z : HPlane => heat z.1 Φ₀ z.2) = fun z => heat z.1 (hm0.mk Φ₀) z.2 := by
    funext z
    exact integral_congr_ae (hm0.ae_eq_mk.mono fun y hy => by simp only [← hy])
  rw [hheat]
  exact stronglyMeasurable_heat_uncurry hm0.stronglyMeasurable_mk

/-- **The heat flow solves the heat equation** (existence for the homogeneous problem): if
`4cS < 1` and `e^{-c|y|²}Φ₀ ∈ L¹`, then `e^{sΔ}Φ₀` is a distributional solution on `[0, S) × ℝ²`
with data `Φ₀`, it has Gaussian growth and attains `Φ₀` in `L¹_loc`. -/
theorem isHeatSolution_heat {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1) {Φ₀ : Plane → ℂ}
    (h₀ : Integrable fun y => Real.exp (-c * ‖y‖ ^ 2) • Φ₀ y) :
    IsHeatSolution S Φ₀ 0 (fun z => heat z.1 Φ₀ z.2) ∧
      GaussGrowth S (fun z => heat z.1 Φ₀ z.2) ∧ HasTrace 1 (fun z => heat z.1 Φ₀ z.2) Φ₀ := by
  have hm0 : AEStronglyMeasurable Φ₀ volume := (stronglyMeasurable_heat_of_gaussW h₀).1
  set f := hm0.mk Φ₀ with hfdef
  have hf : StronglyMeasurable f := hm0.stronglyMeasurable_mk
  have hae : Φ₀ =ᵐ[volume] f := hm0.ae_eq_mk
  have hfi : Integrable fun y => Real.exp (-c * ‖y‖ ^ 2) • f y :=
    h₀.congr (hae.mono fun y hy => by simp only [hy])
  have hheat : (fun z : HPlane => heat z.1 Φ₀ z.2) = fun z => heat z.1 f z.2 := by
    funext z
    exact integral_congr_ae (hae.mono fun y hy => by simp only [hy])
  have htr : HasTrace 1 (fun z => heat z.1 f z.2) Φ₀ := fun K hK =>
    (hasTrace_heat hS hc hf hfi K hK).congr fun s => eLpNorm_congr_ae
      (by filter_upwards [ae_restrict_of_ae hae] with x hx; rw [hx])
  rw [hheat]
  have hfi' := lintegral_gaussW_mul_lt_top (y := fun y : Plane => y) hfi
  have hΨ := measurable_heatL_uncurry hf.eNorm
  have hsb := sliceBound_heatL (S := S) (c := c) hf.eNorm
  have hle : ∀ z ∈ slab S, ‖heat z.1 f z.2‖ₑ ≤ heatL z.1 (fun y => ‖f y‖ₑ) z.2 :=
    fun z hz => enorm_heat_le _ hz.1.1.le _ _
  have hH := stronglyMeasurable_heat_uncurry hf
  refine ⟨⟨?_, ?_, hsb.locIntegrableToZero hS hc hfi' hΨ hH hle, ?_⟩,
    hsb.gaussGrowth hS hc hfi' hΨ hle, htr⟩
  · refine (locallyIntegrable_iff.2 fun K hK => ?_)
    obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
    exact integrableOn_of_gaussW (y := fun y : Plane => y) measurable_id h₀ hK.measurableSet
      fun a ha => mem_closedBall_zero_iff.1 (hρ ha)
  · intro T hT K hK
    exact integrableOn_zero
  · intro η hη hηc hηS
    have h1 := integral_bwdHeatOp_smul_heat hS hc hf hfi' hη hηc hηS
    change ∫ z in slab S, bwdHeatOp η z • heat z.1 f z.2 = _
    rw [h1]
    simp only [Pi.zero_apply, smul_zero, integral_zero, add_zero]
    exact integral_congr_ae (hae.mono fun y hy => by simp only [hy])

end Magnetic
