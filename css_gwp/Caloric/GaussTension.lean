module

public import css_gwp.Caloric.GaussTension.Derivative
public import css_gwp.Magnetic.ParabolicSmoothing
public import css_gwp.Magnetic.ParabolicInterpolation
public import css_gwp.Magnetic.Heat.Initial
public import css_gwp.Magnetic.Heat.Strichartz
import css_gwp.Magnetic.Covariant.IterD

/-!
# Parabolic smoothing for `∇G`

`∂_j G = e^{sΔ} ∂_j Ḡ + ∫₀^s e^{(s-r)Δ} ∂_j |𝐃φ(r)|² dr`, the resulting `L²` bounds and trace, and
the smoothing estimate for `∇G` in `L^∞_s L^p_x` and `L²_{ds/s} L^p_x`, `2 ≤ p ≤ ∞`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

variable {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}

/-! ### `L²` bounds for `∂_j G` -/

/-- `∫₀^s ‖∂_j |𝐃φ(r)|²‖₂ dr`. -/
@[expose] noncomputable def srcInt (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (j : Fin 2)
    (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioo 0 s, eLpNorm (fun x => dSource A φ j (r, x)) 2 volume

/-- `‖∂_j G(s) - e^{sΔ} ∂_j Ḡ‖₂ ≤ ∫₀^s ‖∂_j |𝐃φ|²‖₂`. -/
theorem eLpNorm_dGauss_sub_le (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (j : Fin 2) {s : ℝ}
    (hs : s ∈ Ioo 0 S) :
    eLpNorm (fun x => dGauss A φ j (s, x) - heat s (fun y => (X.dG j y : ℂ)) x) 2 volume ≤
      srcInt A φ j s := by
  have hadm := heatAdm_of_memLp one_le_two (X.memLp_dG j).ofReal (F := ℂ)
  have hc1 : Continuous fun x => dGauss A φ j (s, x) :=
    continuous_slice_of_continuousOn_slab (contDiffOn_dGauss h j).continuousOn hs
  have hc2 : Continuous fun x => heat s (fun y => (X.dG j y : ℂ)) x := continuous_heat hadm hs.1
  have hc : Continuous fun x => dGauss A φ j (s, x) - heat s (fun y => (X.dG j y : ℂ)) x :=
    hc1.sub hc2
  refine eLpNorm_two_le_of_forall_closedBall hc.aestronglyMeasurable fun n => ?_
  set K := Metric.closedBall (0 : Plane) n with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  have hrS : ∀ r ∈ Ioo 0 s, r ∈ Ioo 0 S := fun r hr => ⟨hr.1, hr.2.trans hs.2⟩
  have hm2 : ∀ r ∈ Ioo 0 s, MemLp (fun x => dSource A φ j (r, x)) 2 volume := fun r hr =>
    memLp_dSource_slice hS h hF j (hrS r hr)
  have hheat : ∀ r ∈ Ioo 0 s,
      Continuous fun x => heat (s - r) (fun y => dSource A φ j (r, y)) x := fun r hr =>
    continuous_heat (heatAdm_of_memLp one_le_two (hm2 r hr)) (sub_pos.2 hr.2)
  have hWm : AEStronglyMeasurable
      (fun q : ℝ × Plane => heat (s - q.1) (fun y => dSource A φ j (q.1, y)) q.2)
      ((volume.restrict (Ioo 0 s)).prod (volume.restrict K)) := by
    have hm : AEStronglyMeasurable (fun q : (ℝ × Plane) × Plane =>
        heatKernel (s - q.1.1) (q.1.2 - q.2) • dSource A φ j (q.1.1, q.2))
        (((volume.restrict (Ioo 0 s)).prod (volume.restrict K)).prod (volume : Measure Plane)) := by
      rw [Measure.prod_restrict, Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod,
        ← Measure.volume_eq_prod]
      refine ContinuousOn.aestronglyMeasurable ?_
        ((measurableSet_Ioo.prod hKc.measurableSet).prod MeasurableSet.univ)
      refine ContinuousOn.smul
        (f := fun q : (ℝ × Plane) × Plane => heatKernel (s - q.1.1) (q.1.2 - q.2)) ?_ ?_
      · intro q hq
        have h1 : 0 < s - q.1.1 := sub_pos.2 hq.1.1.2
        refine ContinuousAt.continuousWithinAt ?_
        have h2 : ContinuousAt (fun p : ℝ × Plane => heatKernel p.1 p.2)
            (s - q.1.1, q.1.2 - q.2) :=
          contDiffOn_heatKernel.continuousOn.continuousAt
            ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨h1, mem_univ _⟩)
        exact h2.comp (f := fun q : (ℝ × Plane) × Plane => (s - q.1.1, q.1.2 - q.2))
          (by fun_prop : Continuous fun q : (ℝ × Plane) × Plane =>
            (s - q.1.1, q.1.2 - q.2)).continuousAt
      · refine (contDiffOn_dSource h j).continuousOn.comp
          (f := fun q : (ℝ × Plane) × Plane => (q.1.1, q.2))
          (by fun_prop : Continuous fun q : (ℝ × Plane) × Plane => (q.1.1, q.2)).continuousOn ?_
        intro q hq
        exact ⟨hrS _ hq.1.1, mem_univ _⟩
    exact hm.integral_prod_right'
  have h1 := Heat.eLpNorm_le_lintegral_eLpNorm (μ := volume.restrict K)
    (ν := volume.restrict (Ioo 0 s))
    (f := fun x => dGauss A φ j (s, x) - heat s (fun y => (X.dG j y : ℂ)) x)
    (W := fun r x => heat (s - r) (fun y => dSource A φ j (r, y)) x) (p := 2)
    ENNReal.one_lt_two ENNReal.ofNat_ne_top (memLp_restrict_of_continuous hc hKc) hWm.eNorm
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
      (hheat r hr).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [dGauss_eq_duhamel hS h hF j hs x, add_sub_cancel_left]
      exact eNorm_integral_le_lintegral_eNorm _)
  refine h1.trans (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_)
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (eLpNorm_heat_le_self (hm2 r hr).aestronglyMeasurable (sub_pos.2 hr.2) one_le_two)

/-- `∫₀^S ‖∂_j |𝐃φ|²‖₂ ds ≤ C ‖𝐃φ̄‖₂²`. -/
theorem srcInt_le : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig) (A : HPlane → HPlane →L[ℝ] ℝ)
    (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ j,
    srcInt A φ j S ≤ C * (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2 := by
  obtain ⟨CP, hP⟩ := scaleNorm_srcP_le 0
  obtain ⟨CQ, hQ⟩ := scaleNorm_srcQ_le 0
  refine ⟨4 * (CP * CQ), fun S X A φ hS h hF j => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hPm : AEMeasurable (srcP A φ 0) (volume.restrict (Ioo 0 S)) :=
    Finset.aemeasurable_fun_sum _ fun α _ => aemeasurable_parNorm h.ym.smooth h.smooth _ _ _
  have hQm : AEMeasurable (srcQ A φ 0) (volume.restrict (Ioo 0 S)) :=
    Finset.aemeasurable_fun_sum _ fun α _ => aemeasurable_parNorm h.ym.smooth h.smooth _ _ _
  have h1 : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => dSource A φ j (r, x)) 2 volume ≤
      4 * ((srcP A φ 0 r * srcQ A φ 0 r) * ENNReal.ofReal r⁻¹) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have h2 := iterD_gaussSource_le h hr (m := 0) [j] rfl
    rw [show (1 + ((0 : ℕ) : ℝ) / 2) = 1 by simp, Real.rpow_one] at h2
    have h3 : ((2 * 2 ^ (0 + 1) : ℕ) : ℝ≥0∞) = 4 := by norm_num
    rw [h3] at h2
    change ENNReal.ofReal r * eLpNorm (fun x => dSource A φ j (r, x)) 2 volume ≤ _ at h2
    have h4 : ENNReal.ofReal r * ENNReal.ofReal r⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one]
    calc eLpNorm (fun x => dSource A φ j (r, x)) 2 volume
        = (ENNReal.ofReal r * eLpNorm (fun x => dSource A φ j (r, x)) 2 volume) *
            ENNReal.ofReal r⁻¹ := by rw [mul_right_comm, h4, one_mul]
      _ ≤ (4 * (srcP A φ 0 r * srcQ A φ 0 r)) * ENNReal.ofReal r⁻¹ := mul_le_mul_left h2 _
      _ = _ := mul_assoc _ _ _
  have hPQ : AEMeasurable (fun r => srcP A φ 0 r * srcQ A φ 0 r) (volume.restrict (Ioo 0 S)) :=
    hPm.mul hQm
  calc srcInt A φ j S
      ≤ ∫⁻ r in Ioo 0 S, 4 * ((srcP A φ 0 r * srcQ A φ 0 r) * ENNReal.ofReal r⁻¹) :=
        setLIntegral_mono' measurableSet_Ioo h1
    _ = 4 * scaleNorm (Ioo 0 S) 1 (fun r => srcP A φ 0 r * srcQ A φ 0 r) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, scaleNorm_one_eq hPQ]
    _ ≤ 4 * ((CP * D) * (CQ * D)) :=
        mul_le_mul_right ((scaleNorm_one_mul_le hPm hQm).trans
          (mul_le_mul' (hP S X A φ hS h hF) (hQ S X A φ hS h hF))) _
    _ = _ := by
        push_cast
        ring

/-- `∂_j G ∈ L²` on the slab. -/
theorem memLp_dGauss (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (j : Fin 2) :
    MemLp (dGauss A φ j) 2 (volume.restrict (slab S)) := by
  obtain ⟨C, hC⟩ := srcInt_le
  set M : ℝ≥0∞ := eLpNorm (X.dG j) 2 volume + C * (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2 with hM
  have hMt : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨(X.memLp_dG j).eLpNorm_ne_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top X.dNorm_ne_top)⟩
  have hbound : ∀ s ∈ Ioo 0 S, eLpNorm (fun x => dGauss A φ j (s, x)) 2 volume ≤ M := by
    intro s hs
    have hadm := heatAdm_of_memLp one_le_two (X.memLp_dG j).ofReal (F := ℂ)
    have e1 : (fun x => dGauss A φ j (s, x)) =
        (heat s (fun y => (X.dG j y : ℂ))) +
          fun x => dGauss A φ j (s, x) - heat s (fun y => (X.dG j y : ℂ)) x := by
      funext x; simp
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_heat_le_self (X.memLp_dG j).ofReal.aestronglyMeasurable hs.1
        one_le_two).trans_eq ?_
      exact eLpNorm_congr_norm_ae (X.memLp_dG j).ofReal.aestronglyMeasurable
        (X.memLp_dG j).aestronglyMeasurable (Eventually.of_forall fun y => Complex.norm_real _)
    · refine (eLpNorm_dGauss_sub_le hS h hF j hs).trans ?_
      exact (lintegral_mono_set (Ioo_subset_Ioo_right hs.2.le)).trans (hC S X A φ hS h hF j)
  have hm : AEStronglyMeasurable (dGauss A φ j) (volume.restrict (slab S) : Measure HPlane) :=
    aestronglyMeasurable_of_continuousOn_slab (contDiffOn_dGauss h j).continuousOn
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  have h2 : eLpNorm (dGauss A φ j) 2 (volume.restrict (slab S) : Measure HPlane) ^ 2 < ⊤ := by
    rw [eLpNorm_two_sq hm]
    rw [volume_restrict_slab] at hm ⊢
    rw [lintegral_prod _ (hm.eNorm.pow_const 2)]
    refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ => M ^ 2) fun s hs => ?_).trans_lt ?_
    · have hc : Continuous fun x => dGauss A φ j (s, x) :=
        continuous_slice_of_continuousOn_slab (contDiffOn_dGauss h j).continuousOn hs
      rw [← eLpNorm_two_sq hc.aestronglyMeasurable]
      exact (ENNReal.pow_le_pow_left_iff two_ne_zero).2 (hbound s hs)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hMt.lt_top) measure_Ioo_lt_top
  exact (ENNReal.pow_lt_top_iff.1 h2).resolve_right two_ne_zero

/-- `∂_j G(s) → ∂_j Ḡ` in `L²_loc`. -/
theorem hasTrace_dGauss (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (j : Fin 2) :
    HasTrace 2 (dGauss A φ j) (fun x => (X.dG j x : ℂ)) := by
  intro K _
  obtain ⟨C, hC⟩ := srcInt_le
  set g : ℝ → ℝ≥0∞ := fun r => eLpNorm (fun x => dSource A φ j (r, x)) 2 volume with hg
  have hfin : ∫⁻ r in Ioo 0 S, g r ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.pow_ne_top X.dNorm_ne_top)) (hC S X A φ hS h hF j)
  have h1 : Tendsto (fun s : ℝ => ∫⁻ r in Ioo 0 s, g r) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => (volume.restrict (Ioo 0 S)) (Ioo 0 s)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => 0)
        (h := fun s => ENNReal.ofReal s) tendsto_const_nhds ?_ (fun _ => zero_le) fun s => ?_
      · have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      · exact (Measure.restrict_apply_le _ _).trans (by rw [Real.volume_Ioo, sub_zero])
    refine (tendsto_setLIntegral_zero hfin h2).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo_right hs.2.le)]
  have h3 := tendsto_eLpNorm_heat_sub (X.memLp_dG j).ofReal (f := fun x => (X.dG j x : ℂ))
  have hlim := h1.add h3
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  have hadm := heatAdm_of_memLp one_le_two (X.memLp_dG j).ofReal (F := ℂ)
  have e1 : (fun x => dGauss A φ j (s, x) - (X.dG j x : ℂ)) =
      (fun x => dGauss A φ j (s, x) - heat s (fun y => (X.dG j y : ℂ)) x) +
        (heat s (fun y => (X.dG j y : ℂ)) - fun x => (X.dG j x : ℂ)) := by
    funext x; simp
  rw [e1]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_dGauss_sub_le hS h hF j hs)
  · exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-! ### Smoothing for `∇G` -/

/-- The source norms in the parabolic smoothing estimate are bounded by `‖𝐃φ̄‖₂²`. -/
theorem scaleNorm_dSource_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ j,
    scaleNorm (Ioo 0 S) 1 (parNorm 0 1 m 2 (dSource A φ j)) ≤
      C * (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2 := by
  obtain ⟨CP, hP⟩ := scaleNorm_srcP_le m
  obtain ⟨CQ, hQ⟩ := scaleNorm_srcQ_le m
  set k : ℕ := 2 ^ m * (2 * 2 ^ (m + 1)) with hk
  refine ⟨(k : ℝ≥0) * (CP * CQ), fun S X A φ hS h hF j => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hPm : AEMeasurable (srcP A φ m) (volume.restrict (Ioo 0 S)) :=
    Finset.aemeasurable_fun_sum _ fun α _ => aemeasurable_parNorm h.ym.smooth h.smooth _ _ _
  have hQm : AEMeasurable (srcQ A φ m) (volume.restrict (Ioo 0 S)) :=
    Finset.aemeasurable_fun_sum _ fun α _ => aemeasurable_parNorm h.ym.smooth h.smooth _ _ _
  have hPQ : AEMeasurable (fun r => srcP A φ m r * srcQ A φ m r) (volume.restrict (Ioo 0 S)) :=
    hPm.mul hQm
  have h1 : ∀ r ∈ Ioo 0 S, parNorm 0 1 m 2 (dSource A φ j) r ≤
      ((k : ℝ≥0) : ℝ≥0∞) * (srcP A φ m r * srcQ A φ m r) := by
    intro r hr
    rw [parNorm, Finset.mul_sum]
    have h2 : ∀ J : Fin m → Fin 2, ENNReal.ofReal (r ^ (1 + (m : ℝ) / 2)) *
        eLpNorm (fun x => iterCovD 0 ex (List.ofFn J) (dSource A φ j) (r, x)) 2 volume ≤
          (2 * 2 ^ (m + 1) : ℕ) * (srcP A φ m r * srcQ A φ m r) := by
      intro J
      have e1 : iterCovD 0 ex (List.ofFn J) (dSource A φ j) =
          iterD ex (List.ofFn J ++ [j]) (gaussSource A φ) := by
        rw [iterCovD_zero, iterD_append]
        rfl
      rw [e1]
      exact iterD_gaussSource_le h hr _ (by simp)
    refine (Finset.sum_le_sum fun J _ => h2 J).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [hk]
    simp
  have hsm : AEMeasurable (parNorm 0 1 m 2 (dSource A φ j)) (volume.restrict (Ioo 0 S)) :=
    aemeasurable_parNorm contDiffOn_const (contDiffOn_dSource h j) _ _ _
  calc scaleNorm (Ioo 0 S) 1 (parNorm 0 1 m 2 (dSource A φ j))
      ≤ scaleNorm (Ioo 0 S) 1 (fun r => ((k : ℝ≥0) : ℝ≥0∞) * (srcP A φ m r * srcQ A φ m r)) :=
        scaleNorm_mono measurableSet_Ioo hsm h1
    _ ≤ ((k : ℝ≥0) : ℝ≥0∞) * scaleNorm (Ioo 0 S) 1 (fun r => srcP A φ m r * srcQ A φ m r) :=
        scaleNorm_const_mul_le _ hPQ
    _ ≤ ((k : ℝ≥0) : ℝ≥0∞) * ((CP * D) * (CQ * D)) :=
        mul_le_mul_right ((scaleNorm_one_mul_le hPm hQm).trans
          (mul_le_mul' (hP S X A φ hS h hF) (hQ S X A φ hS h hF))) _
    _ = _ := by
        push_cast
        ring

/-- `L²` smoothing for `∂_j G`, all orders. -/
theorem dGauss_smoothing_two (m : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ j,
    supNorm (Ioo 0 S) (parNorm 0 0 m 2 (dGauss A φ j)) +
        scaleNorm (Ioo 0 S) 2 (parNorm 0 0 (m + 1) 2 (dGauss A φ j)) ≤
      C * (eLpNorm (X.dG j) 2 volume + (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := parabolic_smoothing m
  choose C hC using scaleNorm_dSource_le
  refine ⟨C₀ * (1 + ∑ i ∈ Finset.range (m + 1), C i), fun S X A φ hS h hF j => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set E := eLpNorm (X.dG j) 2 volume with hE
  have h0 : eLpNorm (0 : Plane → ℝ) 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) := by
    simp
  have key := hC₀ S 0 0 (dGauss A φ j) (dSource A φ j) (fun x => (X.dG j x : ℂ)) hS
    (gauss_isYMHeatFlow_zero S) (gauss_hasMagneticData_zero S) h0 (contDiffOn_dGauss h j)
    (fun z hz => parOp_zero_dGauss h j hz) (memLp_dGauss hS h hF j) (hasTrace_dGauss hS h hF j)
  have e1 : eLpNorm (fun x => (X.dG j x : ℂ)) 2 volume = E :=
    eLpNorm_congr_norm_ae (X.memLp_dG j).ofReal.aestronglyMeasurable
      (X.memLp_dG j).aestronglyMeasurable (Eventually.of_forall fun y => Complex.norm_real _)
  rw [e1] at key
  refine key.trans ?_
  have h1 : ∑ i ∈ Finset.range (m + 1), scaleNorm (Ioo 0 S) 1 (parNorm 0 1 i 2 (dSource A φ j)) ≤
      (∑ i ∈ Finset.range (m + 1), (C i : ℝ≥0∞)) * D ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hC i S X A φ hS h hF j
  refine (mul_le_mul_right (add_le_add le_rfl h1) _).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.ofNNReal_finsetSum, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [add_mul, one_mul, mul_add (∑ i ∈ Finset.range (m + 1), (C i : ℝ≥0∞))]
  exact add_le_add le_self_add le_add_self

/-- `(s^{1/2}∇)^{(n)} (s^{1/2} U) = s^{1/2} (s^{1/2}∇)^{(n)} U`. -/
private theorem parNorm_sqrt_mul {U : HPlane → ℂ} (hU : ContDiffOn ℝ ∞ U (slab S)) (α : ℝ)
    (n : ℕ) (p : ℝ≥0∞) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    parNorm 0 α n p (fun z => (√z.1 : ℂ) * U z) s = parNorm 0 (α + 1 / 2) n p U s := by
  have hs0 : 0 < s := hs.1
  have hV : ContDiffOn ℝ ∞ (fun z : HPlane => (√z.1 : ℂ) * U z) (slab S) := by
    refine ContDiffOn.mul ?_ hU
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiffOn.sqrt contDiffOn_fst ?_)
    exact fun z hz => hz.1.1.ne'
  have h1 : ∀ J : List (Fin 2),
      eLpNorm (fun x => iterCovD 0 ex J (fun z => (√z.1 : ℂ) * U z) (s, x)) p volume =
        ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
          eLpNorm (fun x => iterCovD 0 ex J U (s, x)) p volume := by
    intro J
    have e1 : (fun x => iterCovD 0 ex J (fun z => (√z.1 : ℂ) * U z) (s, x)) =
        (√s : ℂ) • fun x => iterCovD 0 ex J U (s, x) := by
      funext x
      rw [iterCovD_zero, iterCovD_zero, iterD_slice hV hs, Pi.smul_apply, iterD_slice hU hs]
      exact congrFun (iterD_fun_const_mul (√s : ℂ) (fun y => U (s, y)) J) x
    rw [e1, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
  unfold parNorm
  simp only [h1]
  rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
    ← Real.rpow_add hs0]
  congr 3
  ring

/-- Parabolic smoothing for `∇G`, `2 ≤ p ≤ ∞`. -/
theorem gauss_smoothing (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (p : ℝ≥0∞), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → 2 ≤ p →
    supNorm (Ioo 0 S) (parNorm 0 (-(p⁻¹).toReal) (n + 1) p (fun z => (gaussField A φ z : ℂ))) +
        scaleNorm (Ioo 0 S) 2
          (parNorm 0 (-(p⁻¹).toReal) (n + 2) p (fun z => (gaussField A φ z : ℂ))) ≤
      C * (∑ j, eLpNorm (X.dG j) 2 volume + (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2) := by
  obtain ⟨Cs, hCs⟩ := parabolic_interpolation_sup
  obtain ⟨Ct, hCt⟩ := parabolic_interpolation
  choose C hC using dGauss_smoothing_two
  set M : ℝ≥0 := ∑ m ∈ Finset.range (n + 3), C m with hM
  refine ⟨2 * (Cs * M) + 4 * (Ct * M), fun S X A φ p hS h hF hp => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set E := ∑ j, eLpNorm (X.dG j) 2 volume with hE
  change supNorm (Ioo 0 S) (parNorm 0 (-(p⁻¹).toReal) (n + 1) p (gaussC A φ)) +
    scaleNorm (Ioo 0 S) 2 (parNorm 0 (-(p⁻¹).toReal) (n + 2) p (gaussC A φ)) ≤ _
  set K : ℝ≥0∞ := M * (E + D ^ 2) with hK
  have h0c : ContDiffOn ℝ ∞ (0 : HPlane → HPlane →L[ℝ] ℝ) (slab S) := contDiffOn_const
  have hU : ∀ j, ContDiffOn ℝ ∞ (dGauss A φ j) (slab S) := contDiffOn_dGauss h
  have hkey : ∀ j, ∀ m ≤ n + 2, supNorm (Ioo 0 S) (parNorm 0 0 m 2 (dGauss A φ j)) +
      scaleNorm (Ioo 0 S) 2 (parNorm 0 0 (m + 1) 2 (dGauss A φ j)) ≤ K := by
    intro j m hm
    refine (hC m S X A φ hS h hF j).trans (mul_le_mul' ?_ (add_le_add ?_ le_rfl))
    · exact_mod_cast Finset.single_le_sum (f := C) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by omega : m < n + 3))
    · exact Finset.single_le_sum (f := fun j => eLpNorm (X.dG j) 2 volume) (fun _ _ => zero_le)
        (Finset.mem_univ j)
  have hsplit : ∀ (f : HPlane → ℂ) (α : ℝ) (m : ℕ) (r : ℝ≥0∞) (s : ℝ),
      parNorm 0 α (m + 1) r f s = ∑ j, parNorm 0 (α + 1 / 2) m r (fun z => fderiv ℝ f z (ex j)) s := by
    intro f α m r s
    rw [parNorm_succ_eq_sum_covD]
    simp only [covD_zero_connection]
  have he : -(p⁻¹).toReal + 1 / 2 = 1 / 2 - (p⁻¹).toReal := by ring
  -- the supremum in heat-time
  have hsup : supNorm (Ioo 0 S) (parNorm 0 (-(p⁻¹).toReal) (n + 1) p (gaussC A φ)) ≤
      2 * (Cs * K) := by
    refine supNorm_le fun s hs => ?_
    rw [hsplit, he, two_mul, Fin.sum_univ_two]
    have : ∀ j, parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (dGauss A φ j) s ≤ Cs * K := fun j =>
      (le_supNorm hs).trans (hCs S 0 (dGauss A φ j) n p K h0c (hU j) hp
        fun m hm => le_self_add.trans (hkey j m hm))
    exact add_le_add (this 0) (this 1)
  -- the norm in `L²_{ds/s}`
  set V : Fin 2 → Fin 2 → HPlane → ℂ := fun j i z =>
    (√z.1 : ℂ) * fderiv ℝ (dGauss A φ j) z (ex i) with hVdef
  have hdU : ∀ j i, ContDiffOn ℝ ∞ (fun z => fderiv ℝ (dGauss A φ j) z (ex i)) (slab S) :=
    fun j i => contDiffOn_fderiv_apply (isOpen_slab S) (hU j) (ex i)
  have hVs : ∀ j i, ContDiffOn ℝ ∞ (V j i) (slab S) := fun j i => by
    refine ContDiffOn.mul ?_ (hdU j i)
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiffOn.sqrt contDiffOn_fst ?_)
    exact fun z hz => hz.1.1.ne'
  have hsc : ∀ j i, scaleNorm (Ioo 0 S) 2
      (parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (V j i)) ≤ Ct * K := by
    intro j i
    refine hCt S 0 (V j i) n p 2 K h0c (hVs j i) hp le_rfl fun m hm => ?_
    refine le_trans ?_ (le_add_self.trans (hkey j m hm))
    refine scaleNorm_mono measurableSet_Ioo (aemeasurable_parNorm h0c (hVs j i) _ _ _)
      fun s hs => ?_
    rw [parNorm_sqrt_mul (hdU j i) _ _ _ hs, hsplit (dGauss A φ j)]
    exact Finset.single_le_sum
      (f := fun i => parNorm 0 (0 + 1 / 2) m 2 (fun z => fderiv ℝ (dGauss A φ j) z (ex i)) s)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  have hL2 : scaleNorm (Ioo 0 S) 2 (parNorm 0 (-(p⁻¹).toReal) (n + 2) p (gaussC A φ)) ≤
      4 * (Ct * K) := by
    have hm : ∀ j i, AEMeasurable (parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (V j i))
        (volume.restrict (Ioo 0 S)) := fun j i => aemeasurable_parNorm h0c (hVs j i) _ _ _
    have h1 : ∀ s ∈ Ioo 0 S, parNorm 0 (-(p⁻¹).toReal) (n + 2) p (gaussC A φ) s ≤
        ∑ j, ∑ i, parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (V j i) s := by
      intro s hs
      rw [hsplit]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hsplit]
      refine Finset.sum_le_sum fun i _ => le_of_eq ?_
      rw [parNorm_sqrt_mul (hdU j i) _ _ _ hs, he]
      rfl
    refine (scaleNorm_mono measurableSet_Ioo
      (aemeasurable_parNorm h0c (contDiffOn_gaussC h) _ _ _) h1).trans ?_
    refine (scaleNorm_sum_le one_le_two _
      (fun j s => ∑ i, parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (V j i) s)).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 2 * (Ct * K)) fun j _ => ?_).trans_eq ?_
    · refine (scaleNorm_sum_le one_le_two _
        (fun i => parNorm 0 (1 / 2 - (p⁻¹).toReal) n p (V j i))).trans ?_
      rw [two_mul, Fin.sum_univ_two]
      exact add_le_add (hsc j 0) (hsc j 1)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      norm_num
  refine (add_le_add hsup hL2).trans_eq ?_
  rw [hK]
  push_cast
  ring

end Magnetic
