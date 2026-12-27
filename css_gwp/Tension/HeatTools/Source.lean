module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.Heat.HeatOp
public import css_gwp.Magnetic.Parabolic.Norms

/-!
# The Duhamel integral of a continuous source in `L¹((0, S) × ℝ²)`

For a continuous source in `L¹((0, S) × ℝ²)` the Duhamel integral converges absolutely at every
point of the slab, it is continuous there, and it is linear in the source: near the point of
evaluation the source is bounded, and away from it the heat kernel is bounded.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

private lemma heatKernel_le_inv_pi {σ : ℝ} (hσ : 0 < σ) {x : Plane} (hx : 1 ≤ ‖x‖) :
    heatKernel σ x ≤ Real.pi⁻¹ := by
  set t : ℝ := (4 * σ)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have h1 : t * Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
    linarith only [Real.add_one_le_exp t]
  have h2 : Real.exp (-(‖x‖ ^ 2) / (4 * σ)) ≤ Real.exp (-t) := by
    refine Real.exp_le_exp.2 ?_
    have h3 : (1 : ℝ) ≤ ‖x‖ ^ 2 := one_le_pow₀ hx
    rw [ht, neg_div, neg_le_neg_iff, div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) h3
  have h4 : (4 * Real.pi * σ)⁻¹ = Real.pi⁻¹ * t := by
    rw [ht, ← mul_inv]; ring_nf
  calc heatKernel σ x ≤ Real.pi⁻¹ * t * Real.exp (-t) := by
        rw [heatKernel, h4]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ Real.pi⁻¹ := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right (inv_nonneg.2 Real.pi_pos.le) h1

private lemma heatKernel_le_inv {σ : ℝ} (hσ : 0 < σ) (x : Plane) :
    heatKernel σ x ≤ (4 * Real.pi * σ)⁻¹ := by
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_div, neg_nonpos]
  positivity

/-- Near a point of the slab, `|e^{(s-r)Δ} N(r)(x)| ≤ M + K ‖N(r)‖_{L¹}` uniformly in `r < s`,
for a source `N` continuous on the slab. -/
private lemma exists_eNorm_heat_source_le {S : ℝ} {N : HPlane → ℂ} (hN : ContinuousOn N (slab S))
    {z₀ : HPlane} (hz₀ : z₀ ∈ slab S) :
    ∃ M K : ℝ≥0∞, M ≠ ⊤ ∧ K ≠ ⊤ ∧ ∀ᶠ z in 𝓝 z₀, ∀ r ∈ Ioo 0 z.1,
      ‖heat (z.1 - r) (fun y => N (r, y)) z.2‖ₑ ≤
        M + K * ∫⁻ y, ‖N (r, y)‖ₑ := by
  obtain ⟨s₀, x₀⟩ := z₀
  have hs₀ : s₀ ∈ Ioo 0 S := mem_slab.1 hz₀
  have h0 : 0 < s₀ := hs₀.1
  have h1 : s₀ < S := hs₀.2
  set Q : Set HPlane := Icc (s₀ / 4) ((s₀ + S) / 2) ×ˢ closedBall x₀ 2 with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hQS : Q ⊆ slab S := fun w hw => mem_slab.2
    ⟨lt_of_lt_of_le (by linarith only [h0]) hw.1.1, hw.1.2.trans_lt (by linarith only [h1])⟩
  obtain ⟨B, hB⟩ := hQc.exists_bound_of_continuousOn (hN.mono hQS)
  set K : ℝ := Real.pi⁻¹ + (Real.pi * s₀)⁻¹ with hK
  have hK1 : Real.pi⁻¹ ≤ K := le_add_of_nonneg_right (by positivity)
  have hK2 : (Real.pi * s₀)⁻¹ ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal K, ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, ?_⟩
  have hU : Ioo (s₀ / 2) ((s₀ + S) / 2) ×ˢ ball x₀ 1 ∈ 𝓝 ((s₀, x₀) : HPlane) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith only [h0]) (by linarith only [h1]))
      (ball_mem_nhds _ one_pos)
  filter_upwards [hU] with z hz r hr
  have hσ : 0 < z.1 - r := sub_pos.2 hr.2
  have hpt : ∀ y : Plane, ‖heatKernel (z.1 - r) (z.2 - y) • N (r, y)‖ₑ ≤
      ENNReal.ofReal B * ENNReal.ofReal (heatKernel (z.1 - r) (z.2 - y)) +
        ENNReal.ofReal K * ‖N (r, y)‖ₑ := by
    intro y
    have hG : 0 ≤ heatKernel (z.1 - r) (z.2 - y) := Heat.heatKernel_nonneg hσ.le _
    rw [eNorm_smul, Real.eNorm_eq_ofReal hG]
    have hfar : heatKernel (z.1 - r) (z.2 - y) ≤ K →
        ENNReal.ofReal (heatKernel (z.1 - r) (z.2 - y)) * ‖N (r, y)‖ₑ ≤
          ENNReal.ofReal B * ENNReal.ofReal (heatKernel (z.1 - r) (z.2 - y)) +
            ENNReal.ofReal K * ‖N (r, y)‖ₑ := fun h =>
      le_add_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)
    rcases lt_or_ge r (z.1 / 2) with hr2 | hr2
    · refine hfar ((heatKernel_le_inv hσ _).trans (le_trans ?_ hK2))
      refine inv_anti₀ (by positivity) ?_
      have h2 : s₀ / 4 < z.1 - r := by linarith only [hz.1.1, hr2]
      nlinarith only [mul_lt_mul_of_pos_left h2 Real.pi_pos]
    rcases le_or_gt ‖z.2 - y‖ 1 with hy | hy
    · have hm : ((r, y) : HPlane) ∈ Q := by
        refine ⟨⟨by linarith only [hr2, hz.1.1], hr.2.le.trans hz.1.2.le⟩, ?_⟩
        have h2 : dist z.2 x₀ < 1 := hz.2
        have h3 : dist y z.2 ≤ 1 := by rwa [dist_comm, dist_eq_norm]
        exact mem_closedBall.2 (by linarith only [dist_triangle y z.2 x₀, h2, h3])
      refine le_add_right ?_
      rw [mul_comm]
      refine mul_le_mul_left ?_ _
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hB _ hm)
    · exact hfar ((heatKernel_le_inv_pi hσ hy.le).trans hK1)
  have hGm : Measurable fun y : Plane => ENNReal.ofReal (heatKernel (z.1 - r) (z.2 - y)) := by
    unfold heatKernel; fun_prop
  calc ‖heat (z.1 - r) (fun y => N (r, y)) z.2‖ₑ
      ≤ ∫⁻ y, ‖heatKernel (z.1 - r) (z.2 - y) • N (r, y)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, (ENNReal.ofReal B * ENNReal.ofReal (heatKernel (z.1 - r) (z.2 - y)) +
          ENNReal.ofReal K * ‖N (r, y)‖ₑ) := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_add_left (hGm.const_mul _), lintegral_const_mul _ hGm,
          Heat.lintegral_heatKernel_sub hσ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- For a source continuous on the slab and in `L¹((0, S) × ℝ²)`, the Duhamel integral converges
absolutely at every point of the slab, almost every time slice of the source is in `L¹`, and the
Duhamel integral is continuous on the slab. -/
theorem duhamel_of_integrable_source {S : ℝ} {N : HPlane → ℂ} (hN : ContinuousOn N (slab S))
    (hi : ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane => N (r, x)) 1 volume < ⊤) :
    (∀ᵐ r ∂volume.restrict (Ioo 0 S), MemLp (fun x : Plane => N (r, x)) 1 volume) ∧
      (∀ z ∈ slab S, IntegrableOn (fun r => heat (z.1 - r) (fun y => N (r, y)) z.2)
        (Ioo 0 z.1)) ∧ ContinuousOn (duhamel N) (slab S) := by
  classical
  set N' : HPlane → ℂ := (slab S).indicator N with hN'
  have hN'm : StronglyMeasurable N' := by
    have : Measurable N' := by
      have := hN.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) (measurableSet_slab S)
      rw [show (fun _ : HPlane => (0 : ℂ)) = 0 from rfl, piecewise_eq_indicator] at this
      exact this
    exact this.stronglyMeasurable
  have hsl : ∀ r ∈ Ioo 0 S, (fun y => N' (r, y)) = fun y => N (r, y) := fun r hr =>
    funext fun y => indicator_of_mem (show (r, y) ∈ slab S from mem_slab.2 hr) _
  have hNs : ∀ r ∈ Ioo 0 S, AEStronglyMeasurable (fun y : Plane => N (r, y)) volume :=
    fun r hr => (continuous_slice_of_continuousOn_slab hN hr).aestronglyMeasurable
  set g : ℝ → ℝ≥0∞ := fun r => ∫⁻ y, ‖N' (r, y)‖ₑ with hg
  have hgm : Measurable g := Measurable.lintegral_prod_right' (f := fun w => ‖N' w‖ₑ)
    hN'm.eNorm
  have hgN : ∀ r ∈ Ioo 0 S, g r = ∫⁻ y, ‖N (r, y)‖ₑ := fun r hr =>
    lintegral_congr fun y => by rw [congrFun (hsl r hr) y]
  have hgi : ∫⁻ r in Ioo 0 S, g r < ⊤ := by
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_) hi
    rw [hgN r hr, eLpNorm_one_eq_lintegral_eNorm (hNs r hr)]
  have hgfin : ∀ᵐ r ∂volume.restrict (Ioo 0 S), g r < ⊤ := ae_lt_top hgm hgi.ne
  have hmem : ∀ᵐ r ∂volume.restrict (Ioo 0 S), MemLp (fun x : Plane => N (r, x)) 1 volume := by
    filter_upwards [hgfin, ae_restrict_mem measurableSet_Ioo] with r hr hr'
    refine (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 ?_
    rwa [eLpNorm_one_eq_lintegral_eNorm (hNs r hr'), ← hgN r hr']
  -- the integrand, extended by zero outside `(0, s)`
  set F : HPlane → ℝ → ℂ := fun z r =>
    (Ioo 0 z.1).indicator (fun r => heat (z.1 - r) (fun y => N' (r, y)) z.2) r with hF
  have hFm : ∀ z : HPlane, AEStronglyMeasurable (F z) volume := by
    intro z
    refine (StronglyMeasurable.indicator ?_ measurableSet_Ioo).aestronglyMeasurable
    have hk : Measurable fun p : ℝ × Plane => heatKernel (z.1 - p.1) (z.2 - p.2) :=
      Heat.measurable_heatKernel_uncurry.comp
        (f := fun p : ℝ × Plane => (z.1 - p.1, z.2 - p.2)) (by fun_prop)
    exact StronglyMeasurable.integral_prod_right' (ν := volume)
      (f := fun p : ℝ × Plane => heatKernel (z.1 - p.1) (z.2 - p.2) • N' p)
      (hk.stronglyMeasurable.smul hN'm)
  have hdF : ∀ z : HPlane, z.1 < S → duhamel N z = ∫ r, F z r := by
    intro z hz
    rw [hF, integral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [hsl r ⟨hr.1, hr.2.trans hz⟩]
  have key : ∀ z₀ ∈ slab S,
      IntegrableOn (fun r => heat (z₀.1 - r) (fun y => N (r, y)) z₀.2) (Ioo 0 z₀.1) ∧
        ContinuousAt (duhamel N) z₀ := by
    intro z₀ hz₀
    have hs₀ : z₀.1 ∈ Ioo 0 S := mem_slab.1 hz₀
    obtain ⟨M, K, hM, hK, hev⟩ := exists_eNorm_heat_source_le hN hz₀
    set b : ℝ → ℝ := (Ioo 0 S).indicator (fun r => (M + K * g r).toReal) with hb
    have hbi : Integrable b := by
      refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
      refine integrable_toReal_of_lintegral_ne_top
        ((hgm.const_mul K).const_add M).aemeasurable ?_
      rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ hK, setLIntegral_const]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hM measure_Ioo_lt_top.ne,
        ENNReal.mul_ne_top hK hgi.ne⟩
    have hbound : ∀ᶠ z in 𝓝 z₀, ∀ᵐ r, ‖F z r‖ ≤ b r := by
      filter_upwards [hev, continuous_fst.continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds hs₀)] with z hz hzS
      have : ∀ᵐ r, r ∈ Ioo 0 S → g r < ⊤ := (ae_restrict_iff' measurableSet_Ioo).1 hgfin
      filter_upwards [this] with r hr
      by_cases hrz : r ∈ Ioo 0 z.1
      · have hrS : r ∈ Ioo 0 S := ⟨hrz.1, hrz.2.trans hzS.2⟩
        have hfin : M + K * g r ≠ ⊤ :=
          ENNReal.add_ne_top.2 ⟨hM, ENNReal.mul_ne_top hK (hr hrS).ne⟩
        simp only [hF, hb, indicator_of_mem hrz, indicator_of_mem hrS, hsl r hrS]
        rw [← toReal_eNorm]
        refine ENNReal.toReal_mono hfin ?_
        rw [hgN r hrS]
        exact hz r hrz
      · simp only [hF, indicator_of_notMem hrz, norm_zero, hb]
        exact indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _
    constructor
    · have hF₀ : Integrable (F z₀) := hbi.mono' (hFm z₀) hbound.self_of_nhds
      rw [hF, integrable_indicator_iff measurableSet_Ioo] at hF₀
      refine hF₀.congr_fun (fun r hr => ?_) measurableSet_Ioo
      simp only [hsl r ⟨hr.1, hr.2.trans hs₀.2⟩]
    have heq : (fun z => ∫ r, F z r) =ᶠ[𝓝 z₀] duhamel N := by
      filter_upwards [continuous_fst.continuousAt.eventually_mem
        (isOpen_Iio.mem_nhds hs₀.2)] with z hz
      exact (hdF z hz).symm
    refine ContinuousAt.congr ?_ heq
    refine continuousAt_of_dominated (Eventually.of_forall hFm) hbound hbi ?_
    have hne : ∀ᵐ r : ℝ, r ≠ z₀.1 := by
      rw [ae_iff]
      simp
    have : ∀ᵐ r, r ∈ Ioo 0 S → MemLp (fun x : Plane => N (r, x)) 1 volume :=
      (ae_restrict_iff' measurableSet_Ioo).1 hmem
    filter_upwards [hne, this] with r hr hrm
    by_cases hr' : r ∈ Ioo 0 z₀.1
    · have hrS : r ∈ Ioo 0 S := ⟨hr'.1, hr'.2.trans hs₀.2⟩
      have hev' : (fun z : HPlane => F z r) =ᶠ[𝓝 z₀]
          fun z => heat (z.1 - r) (fun y => N (r, y)) z.2 := by
        filter_upwards [continuous_fst.continuousAt.eventually_mem
          (isOpen_Ioi.mem_nhds (show r < z₀.1 from hr'.2))] with z hz
        simp only [hF]
        rw [indicator_of_mem (show r ∈ Ioo 0 z.1 from ⟨hr'.1, hz⟩), hsl r hrS]
      refine ContinuousAt.congr ?_ hev'.symm
      have hadm := Heat.heatAdm_of_memLp le_rfl (hrm hrS)
      have h2 : ContinuousAt (fun q : ℝ × Plane => heat q.1 (fun y => N (r, y)) q.2)
          (z₀.1 - r, z₀.2) :=
        (Heat.contDiffOn_heat hadm).continuousOn.continuousAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨sub_pos.2 hr'.2, mem_univ _⟩)
      exact h2.comp (f := fun z : HPlane => (z.1 - r, z.2))
        (by fun_prop : Continuous fun z : HPlane => (z.1 - r, z.2)).continuousAt
    · have hev' : (fun z : HPlane => F z r) =ᶠ[𝓝 z₀] fun _ => 0 := by
        rcases le_or_gt r 0 with h0 | h0
        · refine Eventually.of_forall fun z => ?_
          simp only [hF]
          exact indicator_of_notMem (show r ∉ Ioo 0 z.1 from fun hc => not_lt.2 h0 hc.1) _
        · have h1 : z₀.1 < r := lt_of_le_of_ne (not_lt.1 fun hc => hr' ⟨h0, hc⟩) hr.symm
          filter_upwards [continuous_fst.continuousAt.eventually_mem
            (isOpen_Iio.mem_nhds h1)] with z hz
          simp only [hF]
          exact indicator_of_notMem (show r ∉ Ioo 0 z.1 from fun hc => lt_asymm hz hc.2) _
      exact continuousAt_const.congr hev'.symm
  exact ⟨hmem, fun z hz => (key z hz).1, fun z hz => (key z hz).2.continuousWithinAt⟩

/-- The Duhamel integral is linear on continuous sources in `L¹((0, S) × ℝ²)`. -/
theorem duhamel_sub_of_integrable {S : ℝ} {N N' : HPlane → ℂ} (hN : ContinuousOn N (slab S))
    (hN' : ContinuousOn N' (slab S))
    (hi : ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane => N (r, x)) 1 volume < ⊤)
    (hi' : ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane => N' (r, x)) 1 volume < ⊤) {z : HPlane}
    (hz : z ∈ slab S) : duhamel (fun w => N w - N' w) z = duhamel N z - duhamel N' z := by
  obtain ⟨hm, hint, -⟩ := duhamel_of_integrable_source hN hi
  obtain ⟨hm', hint', -⟩ := duhamel_of_integrable_source hN' hi'
  have hsub : Ioo 0 z.1 ⊆ Ioo 0 S := Ioo_subset_Ioo_right (mem_slab.1 hz).2.le
  unfold duhamel
  rw [← integral_sub (hint z hz) (hint' z hz)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hm,
    ae_restrict_of_ae_restrict_of_subset hsub hm', ae_restrict_mem measurableSet_Ioo]
    with r h h' hr
  exact Heat.heat_sub (Heat.heatAdm_of_memLp le_rfl h) (Heat.heatAdm_of_memLp le_rfl h')
    (sub_pos.2 hr.2) z.2

end Magnetic
