module

public import css_gwp.Magnetic.HeatPropagator
public import css_gwp.Magnetic.LinearDefs

/-!
# The Duhamel integral in `L²_x`

Minkowski's inequality and parabolic smoothing give
`‖∫₀^s e^{(s-r)Δ} N(r) dr‖₂ ≤ C ∫₀^s (s-r)^{-(1/q-1/2)} ‖N(r)‖_q dr` for `1 ≤ q ≤ 2`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `‖∫₀^s e^{(s-s')Δ} N(s') ds'‖_{L²} ≲ ∫₀^s (s-s')^{-(1/q-1/2)} ‖N(s')‖_{L^q} ds'` for
`1 ≤ q ≤ 2`. -/
theorem eLpNorm_duhamel_le : ∃ C : ℝ≥0, ∀ (q : ℝ≥0∞) (S s : ℝ) (N : HPlane → ℂ), 1 ≤ q → q ≤ 2 →
    ContinuousOn N (slab S) → s ∈ Ioc 0 S →
    eLpNorm (fun x : Plane => duhamel N (s, x)) 2 volume ≤
      C * ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-((q⁻¹).toReal - 1 / 2))) *
        eLpNorm (fun x : Plane => N (r, x)) q volume := by
  obtain ⟨C0, hC0⟩ := heat_smoothing 0
  set C : ℝ≥0 := max C0 1 with hC
  have hC1 : (C : ℝ≥0∞) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ C := le_max_right _ _
    exact_mod_cast (zero_lt_one.trans_le this).ne'
  refine ⟨C, fun q S s N hq1 hq2 hN hs => ?_⟩
  classical
  set α : ℝ := (q⁻¹).toReal - 1 / 2 with hα
  -- a measurable representative of the source
  set N' : HPlane → ℂ := (slab S).indicator N with hN'
  have hN'm : StronglyMeasurable N' := by
    have : Measurable N' := by
      have := hN.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) (measurableSet_slab S)
      rw [show (fun _ : HPlane => (0 : ℂ)) = 0 from rfl, piecewise_eq_indicator] at this
      exact this
    exact this.stronglyMeasurable
  set W : ℝ → Plane → ℂ := fun r x => heat (s - r) (fun y => N' (r, y)) x with hW
  have hWm : StronglyMeasurable fun p : ℝ × Plane => W p.1 p.2 := by
    have hk : Measurable fun p : (ℝ × Plane) × Plane => heatKernel (s - p.1.1) (p.1.2 - p.2) :=
      Heat.measurable_heatKernel_uncurry.comp
        (f := fun p : (ℝ × Plane) × Plane => (s - p.1.1, p.1.2 - p.2)) (by fun_prop)
    have hm : StronglyMeasurable fun p : (ℝ × Plane) × Plane => N' (p.1.1, p.2) :=
      hN'm.comp_measurable (by fun_prop)
    exact StronglyMeasurable.integral_prod_right' (ν := volume) (hk.stronglyMeasurable.smul hm)
  have hsub : ∀ r ∈ Ioo 0 s, r ∈ Ioo 0 S := fun r hr => ⟨hr.1, hr.2.trans_le hs.2⟩
  have hsl : ∀ r ∈ Ioo 0 s, (fun y => N' (r, y)) = fun y => N (r, y) := fun r hr =>
    funext fun y => indicator_of_mem (show (r, y) ∈ slab S from mem_slab.2 (hsub r hr)) _
  set d : Plane → ℂ := fun x => duhamel N (s, x) with hd
  have hdW : ∀ x : Plane, d x = ∫ r in Ioo 0 s, W r x := by
    intro x
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [hW, hsl r hr]
  have hdm : StronglyMeasurable d := by
    have h := StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioo 0 s)) hWm
    rwa [show d = fun x => ∫ r in Ioo 0 s, W r x from funext hdW]
  have hpt : ∀ x : Plane, ‖d x‖ₑ ≤ ∫⁻ r in Ioo 0 s, ‖W r x‖ₑ := by
    intro x
    rw [hdW x]
    exact eNorm_integral_le_lintegral_eNorm _
  -- truncations in space and in size, so that Minkowski's inequality applies
  set A : ℕ → Set Plane := fun n => Metric.closedBall (0 : Plane) n ∩ {x | ‖d x‖ ≤ n} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_closedBall.inter (measurableSet_le hdm.norm.measurable measurable_const)
  set f : ℕ → Plane → ℂ := fun n => (A n).indicator d with hf
  have hfm : ∀ n, MemLp (f n) 2 volume := fun n => by
    refine (memLp_indicator_iff_restrict (hAm n).nullMeasurableSet).2 ?_
    have : IsFiniteMeasure (volume.restrict (A n)) := isFiniteMeasure_restrict.2
      ((measure_mono inter_subset_left).trans_lt
        (isCompact_closedBall (0 : Plane) n).measure_lt_top).ne
    exact MemLp.of_bound hdm.aestronglyMeasurable n
      (ae_restrict_of_forall_mem (hAm n) fun x hx => hx.2)
  set R : ℝ≥0∞ := ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-α)) *
      eLpNorm (fun x : Plane => N (r, x)) q volume with hR
  have hslice : ∀ r ∈ Ioo 0 s, eLpNorm (W r) 2 volume ≤
      C * (ENNReal.ofReal ((s - r) ^ (-α)) * eLpNorm (fun x : Plane => N (r, x)) q volume) := by
    intro r hr
    have hσ : 0 < s - r := sub_pos.2 hr.2
    have hpos : ENNReal.ofReal ((s - r) ^ (-α)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hσ _)).ne'
    by_cases htop : eLpNorm (fun x : Plane => N (r, x)) q volume = ⊤
    · rw [htop, ENNReal.mul_top hpos, ENNReal.mul_top hC1]
      exact le_top
    have hmem : MemLp (fun y => N (r, y)) q volume :=
      (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq1).ne').2 (lt_top_iff_ne_top.2 htop)
    have h := hC0 2 q (fun y => N (r, y)) (s - r) hq1 hq2 hmem hσ
    have he : (q⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal + ((0 : ℕ) : ℝ) / 2 = α := by
      simp [hα]
    have h0 : gradNorm 0 2 (heat (s - r) fun y => N (r, y)) = eLpNorm (W r) 2 volume := by
      simp [gradNorm, iterD, hW, hsl r hr]
    rw [he, h0] at h
    have h1 : ENNReal.ofReal ((s - r) ^ (-α)) * ENNReal.ofReal ((s - r) ^ α) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hσ, neg_add_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    calc eLpNorm (W r) 2 volume
        = ENNReal.ofReal ((s - r) ^ (-α)) *
            (ENNReal.ofReal ((s - r) ^ α) * eLpNorm (W r) 2 volume) := by
          rw [← mul_assoc, h1, one_mul]
      _ ≤ ENNReal.ofReal ((s - r) ^ (-α)) *
            (C * eLpNorm (fun x : Plane => N (r, x)) q volume) := by
          exact mul_le_mul_right (h.trans (mul_le_mul_left
            (ENNReal.coe_le_coe.2 (le_max_left _ _)) _)) _
      _ = _ := by ring
  have hbound : ∀ n, eLpNorm (f n) 2 volume ≤ C * R := by
    intro n
    refine (Heat.eLpNorm_le_lintegral_eLpNorm (W := W) (ν := volume.restrict (Ioo 0 s))
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top (hfm n) hWm.eNorm.aemeasurable
      (Eventually.of_forall fun r => (hWm.comp_measurable
        (measurable_prodMk_left (x := r))).aestronglyMeasurable)
      (Eventually.of_forall fun x => (eNorm_indicator_le_eNorm_self _ _).trans (hpt x))).trans ?_
    rw [hR, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact setLIntegral_mono' measurableSet_Ioo hslice
  have hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (d x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max ‖x‖ ‖d x‖)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hn' : max ‖x‖ ‖d x‖ ≤ n := hn₀.trans (by exact_mod_cast hn)
    refine (indicator_of_mem ?_ d).symm
    exact ⟨mem_closedBall_zero_iff.2 ((le_max_left _ _).trans hn'), (le_max_right _ _).trans hn'⟩
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hfm n).aestronglyMeasurable) _
    hdm.aestronglyMeasurable (Eventually.of_forall hlim)).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall hbound)

end Magnetic
