module

public import css_gwp.Magnetic.Parabolic.Norms
public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.Heat.Strichartz
public import css_gwp.Caloric.LowHigh
public import css_gwp.Caloric.GradientSmoothing.Tools

/-!
# General facts used for the difference of the higher order terms

Measurability of the Duhamel integral of a continuous source, Minkowski's inequality with the heat
propagator kept inside the integral, Cauchy–Schwarz in `ds/s`, and splitting of `L²_{ds/s}(0, S)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {S : ℝ}

/-- The Duhamel integral of a continuous source is a.e. strongly measurable on
`(0, S) × ℝ²`. -/
theorem aestronglyMeasurable_duhamel {N : HPlane → ℂ} (hN : ContinuousOn N (slab S)) :
    AEStronglyMeasurable (duhamel N)
      (((volume : Measure ℝ).restrict (Ioo 0 S)).prod (volume : Measure Plane)) := by
  classical
  set M : HPlane → ℂ := (slab S).indicator N with hM
  have hMm : StronglyMeasurable M := by
    have h := hN.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) (measurableSet_slab S)
    rw [show (fun _ : HPlane => (0 : ℂ)) = 0 from rfl, piecewise_eq_indicator] at h
    exact h.stronglyMeasurable
  have hW : StronglyMeasurable fun q : HPlane × ℝ =>
      heat (q.1.1 - q.2) (fun y => M (q.2, y)) q.1.2 := by
    have hk : Measurable fun p : (HPlane × ℝ) × Plane =>
        heatKernel (p.1.1.1 - p.1.2) (p.1.1.2 - p.2) :=
      Heat.measurable_heatKernel_uncurry.comp
        (f := fun p : (HPlane × ℝ) × Plane => (p.1.1.1 - p.1.2, p.1.1.2 - p.2)) (by fun_prop)
    have hm : StronglyMeasurable fun p : (HPlane × ℝ) × Plane => M (p.1.2, p.2) :=
      hMm.comp_measurable (by fun_prop)
    exact StronglyMeasurable.integral_prod_right' (ν := volume) (hk.stronglyMeasurable.smul hm)
  set A : Set (HPlane × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1.1} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
  have hG : StronglyMeasurable fun z : HPlane => ∫ r, A.indicator
      (fun q : HPlane × ℝ => heat (q.1.1 - q.2) (fun y => M (q.2, y)) q.1.2) (z, r) :=
    StronglyMeasurable.integral_prod_right' (ν := volume) (hW.indicator hAm)
  refine hG.aestronglyMeasurable.congr ?_
  have hae : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Ioo 0 S)).prod (volume : Measure Plane),
      z.1 ∈ Ioo 0 S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hae] with z hz
  unfold duhamel
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  beta_reduce
  by_cases hr : r ∈ Ioo 0 z.1
  · have h1 : (fun y => M (r, y)) = fun y => N (r, y) := funext fun y =>
      indicator_of_mem (show (r, y) ∈ slab S from mem_slab.2 ⟨hr.1, hr.2.trans hz.2⟩) _
    rw [indicator_of_mem (show (z, r) ∈ A from hr), indicator_of_mem hr, h1]
  · rw [indicator_of_notMem (show (z, r) ∉ A from hr), indicator_of_notMem hr]

/-- `s ↦ ‖(∂_s - Δ)⁻¹N(s) - (∂_s - Δ)⁻¹N'(s)‖_{L²_x}` is measurable on `(0, S)`. -/
theorem aemeasurable_eLpNorm_duhamel_sub {N N' : HPlane → ℂ} (hN : ContinuousOn N (slab S))
    (hN' : ContinuousOn N' (slab S)) :
    AEMeasurable (fun s => eLpNorm (fun x : Plane => duhamel N (s, x) - duhamel N' (s, x)) 2
      volume) (volume.restrict (Ioo 0 S)) := by
  have h := (aestronglyMeasurable_duhamel hN).sub (aestronglyMeasurable_duhamel hN')
  have h2 : AEMeasurable (fun z : HPlane => ‖duhamel N z - duhamel N' z‖ₑ ^ (2 : ℝ))
      (((volume : Measure ℝ).restrict (Ioo 0 S)).prod (volume : Measure Plane)) :=
    h.eNorm.pow_const _
  refine (h2.lintegral_prod_right'.pow_const (1 / 2 : ℝ)).congr ?_
  filter_upwards [h.prodMk_left] with s hs
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (f := fun x : Plane => duhamel N (s, x) - duhamel N' (s, x)) hs]
  simp

/-- **Minkowski's inequality** for the Duhamel integral, with the heat propagator kept inside:
`‖∫₀^s e^{(s-r)Δ}N(r) dr‖₂ ≤ ∫₀^s B(r) dr` if `‖e^{(s-r)Δ}N(r)‖₂ ≤ B(r)`. -/
theorem eLpNorm_duhamel_le_lintegral_heat {s : ℝ} (hs : s ∈ Ioo 0 S) {N : HPlane → ℂ}
    (hN : ContinuousOn N (slab S)) (B : ℝ → ℝ≥0∞)
    (hB : ∀ r ∈ Ioo 0 s, eLpNorm (heat (s - r) fun y : Plane => N (r, y)) 2 volume ≤ B r) :
    eLpNorm (fun x : Plane => duhamel N (s, x)) 2 volume ≤ ∫⁻ r in Ioo 0 s, B r := by
  classical
  set d : Plane → ℂ := fun x => duhamel N (s, x) with hddef
  set N' : HPlane → ℂ := (slab S).indicator N with hN'
  have hN'm : StronglyMeasurable N' := by
    have h := hN.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) (measurableSet_slab S)
    rw [show (fun _ : HPlane => (0 : ℂ)) = 0 from rfl, piecewise_eq_indicator] at h
    exact h.stronglyMeasurable
  set W : ℝ → Plane → ℂ := fun r x => heat (s - r) (fun y => N' (r, y)) x with hW
  have hWm : StronglyMeasurable fun q : ℝ × Plane => W q.1 q.2 := by
    have hk : Measurable fun p : (ℝ × Plane) × Plane => heatKernel (s - p.1.1) (p.1.2 - p.2) :=
      Heat.measurable_heatKernel_uncurry.comp
        (f := fun p : (ℝ × Plane) × Plane => (s - p.1.1, p.1.2 - p.2)) (by fun_prop)
    have hm : StronglyMeasurable fun p : (ℝ × Plane) × Plane => N' (p.1.1, p.2) :=
      hN'm.comp_measurable (by fun_prop)
    exact StronglyMeasurable.integral_prod_right' (ν := volume) (hk.stronglyMeasurable.smul hm)
  have hsl : ∀ r ∈ Ioo 0 s, (fun y => N' (r, y)) = fun y => N (r, y) := fun r hr =>
    funext fun y => indicator_of_mem (show (r, y) ∈ slab S from
      mem_slab.2 ⟨hr.1, hr.2.trans hs.2⟩) _
  have hd : d = fun x => ∫ r in Ioo 0 s, W r x := by
    funext x
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [hW, hsl r hr]
  have hpt : ∀ x : Plane, ‖d x‖ₑ ≤ ∫⁻ r in Ioo 0 s, ‖W r x‖ₑ := by
    intro x
    rw [hd]
    exact eNorm_integral_le_lintegral_eNorm _
  have hdm : StronglyMeasurable d := by
    rw [hd]
    exact StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioo 0 s)) hWm
  set T : ℕ → Set Plane := fun n => Metric.closedBall (0 : Plane) n ∩ {x | ‖d x‖ ≤ n} with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n =>
    measurableSet_closedBall.inter (measurableSet_le hdm.norm.measurable measurable_const)
  set f : ℕ → Plane → ℂ := fun n => (T n).indicator d with hf
  have hfm : ∀ n, MemLp (f n) 2 volume := by
    intro n
    refine (memLp_indicator_iff_restrict (hTm n).nullMeasurableSet).2 ?_
    have : IsFiniteMeasure (volume.restrict (T n)) := by
      refine isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left))
      exact (isCompact_closedBall (0 : Plane) (n : ℝ)).measure_lt_top.ne
    exact MemLp.of_bound hdm.aestronglyMeasurable n
      (ae_restrict_of_forall_mem (hTm n) fun x hx => hx.2)
  have hbound : ∀ n, eLpNorm (f n) 2 volume ≤ ∫⁻ r in Ioo 0 s, B r := by
    intro n
    refine (Heat.eLpNorm_le_lintegral_eLpNorm (W := W) (ν := volume.restrict (Ioo 0 s))
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top (hfm n) hWm.eNorm.aemeasurable
      (Eventually.of_forall fun r => (hWm.comp_measurable
        (measurable_prodMk_left (x := r))).aestronglyMeasurable)
      (Eventually.of_forall fun x => (eNorm_indicator_le_eNorm_self _ _).trans (hpt x))).trans ?_
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    simp only [hW, hsl r hr]
    exact hB r hr
  have hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (d x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max ‖x‖ ‖d x‖)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    refine (indicator_of_mem ?_ d).symm
    have h1 : max ‖x‖ ‖d x‖ ≤ n := hn₀.trans (by exact_mod_cast hn)
    exact ⟨mem_closedBall_zero_iff.2 ((le_max_left _ _).trans h1), (le_max_right _ _).trans h1⟩
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hfm n).aestronglyMeasurable) _
    hdm.aestronglyMeasurable (Eventually.of_forall hlim)).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- Cauchy–Schwarz in `ds/s`: `∫_{(0,s)} g H ds/s ≤ ‖g‖_{L²_{ds/s}(0,S)} ‖H‖_{L²_{ds/s}(0,S)}`. -/
theorem lintegral_mul_le_scaleNorm_two {s : ℝ} (hs : s ≤ S) {g H : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioo 0 S)))
    (hH : AEMeasurable H (volume.restrict (Ioo 0 S))) :
    ∫⁻ r in Ioo 0 s, g r * H r * ENNReal.ofReal r⁻¹ ≤
      scaleNorm (Ioo 0 S) 2 g * scaleNorm (Ioo 0 S) 2 H := by
  have hac := heatMeasure_absolutelyContinuous (Ioo 0 S)
  have h2 : ∀ {f : ℝ → ℝ≥0∞}, AEMeasurable f (volume.restrict (Ioo 0 S)) →
      scaleNorm (Ioo 0 S) 2 f = (∫⁻ r, f r ^ (2 : ℝ) ∂heatMeasure (Ioo 0 S)) ^ (1 / 2 : ℝ) := by
    intro f hf
    rw [scaleNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hf.mono_ac hac).aestronglyMeasurable]
    simp
  rw [h2 hg, h2 hH]
  refine le_trans (lintegral_mono_set (Ioo_subset_Ioo le_rfl hs)) ?_
  rw [← lintegral_heatMeasure (g := fun r => g r * H r) (hg.mul hH)]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two (hg.mono_ac hac)
    (hH.mono_ac hac)

/-- A bound `F(s) ≤ a √s` on `(0, s₀)` and `F(s) ≤ b` on `[s₀, S)` gives
`‖F‖_{L²_{ds/s}(0,S)} ≤ a √s₀ + b log^{1/2}(S/s₀)`. -/
theorem scaleNorm_two_le_split {s₀ a : ℝ} (hs₀ : 0 < s₀) (hS : s₀ ≤ S) (ha : 0 ≤ a)
    {F : ℝ → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict (Ioo 0 S))) {B : ℝ≥0∞}
    (h1 : ∀ s ∈ Ioo 0 s₀, F s ≤ ENNReal.ofReal (a * √s))
    (h2 : ∀ s ∈ Ico s₀ S, F s ≤ B) :
    scaleNorm (Ioo 0 S) 2 F ≤ ENNReal.ofReal a * ENNReal.ofReal (√s₀) +
      B * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) := by
  have hrestr : ∀ {I : Set ℝ}, MeasurableSet I → I ⊆ Ioo 0 S →
      (heatMeasure (Ioo 0 S)).restrict I = heatMeasure I := by
    intro I hI hsub
    rw [heatMeasure, restrict_withDensity hI, Measure.restrict_restrict hI,
      inter_eq_left.2 hsub, heatMeasure]
  set u : ℝ → ℝ≥0∞ := (Ioo 0 s₀).indicator fun s => ENNReal.ofReal a * ENNReal.ofReal (√s) with hu
  set v : ℝ → ℝ≥0∞ := (Ico s₀ S).indicator fun _ => B with hv
  have hsub1 : Ioo 0 s₀ ⊆ Ioo 0 S := Ioo_subset_Ioo le_rfl hS
  have hsub2 : Ico s₀ S ⊆ Ioo 0 S := fun s hs => ⟨hs₀.trans_le hs.1, hs.2⟩
  have huv : scaleNorm (Ioo 0 S) 2 F ≤ scaleNorm (Ioo 0 S) 2 (fun s => u s + v s) := by
    refine scaleNorm_mono measurableSet_Ioo hF fun s hs => ?_
    rcases lt_or_ge s s₀ with h | h
    · refine (h1 s ⟨hs.1, h⟩).trans (le_add_right ?_)
      rw [hu, indicator_of_mem (show s ∈ Ioo 0 s₀ from ⟨hs.1, h⟩), ENNReal.ofReal_mul ha]
    · refine (h2 s ⟨h, hs.2⟩).trans (le_add_left ?_)
      rw [hv, indicator_of_mem (show s ∈ Ico s₀ S from ⟨h, hs.2⟩)]
  refine huv.trans ((scaleNorm_add_le (by norm_num) _ _).trans (add_le_add ?_ ?_))
  · rw [scaleNorm, hu, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      hrestr measurableSet_Ioo hsub1, ← scaleNorm, ← scaleNorm_two_sqrt hs₀.le]
    exact scaleNorm_const_mul_le (Real.toNNReal a) (by fun_prop)
  · rw [scaleNorm, hv, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ico.nullMeasurableSet,
      hrestr measurableSet_Ico hsub2]
    have hlog : heatMeasure (Ico s₀ S) univ = ENNReal.ofReal (Real.log (S / s₀)) := by
      rw [← heatMeasure_Ioo_univ hs₀ hS, heatMeasure, heatMeasure,
        Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    rcases hS.eq_or_lt with h | h
    · simp [h, heatMeasure]
    have h0 : heatMeasure (Ico s₀ S) ≠ 0 := by
      intro h0
      rw [h0, FunLike.coe_zero, Pi.zero_apply] at hlog
      exact absurd hlog.symm (ENNReal.ofReal_pos.2
        (Real.log_pos ((one_lt_div hs₀).2 h))).ne'
    rw [eLpNorm_const B (by norm_num) h0, hlog, eNorm_eq_self,
      ENNReal.ofReal_rpow_of_nonneg (Real.log_nonneg ((one_le_div hs₀).2 hS)) (by norm_num)]
    simp

end Magnetic
