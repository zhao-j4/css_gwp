module

public import css_gwp.Caloric.SmoothExt
public import css_gwp.Caloric.GaussTension.Duhamel
public import css_gwp.Caloric.Energy
public import css_gwp.Caloric.GradientSmoothing
public import css_gwp.Magnetic.ParabolicEnergy
public import css_gwp.Magnetic.Heat.Initial
import css_gwp.Caloric.MagneticDiff.Energy
import css_gwp.Caloric.DuhamelMinkowski
import css_gwp.Tension.ElectricDiff.Terms

/-!
# The difference of the Gauss tension fields of two caloric solutions

`δG` solves the heat equation with data `δḠ` and source `δ|𝐃φ|²`; the parabolic energy estimate
gives `eq:gauss-diff`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

variable {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}

/-- The Duhamel integrand of `|𝐃φ|²` is integrable in the intermediate time. -/
private lemma gd_integrableOn (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) {s : ℝ}
    (hs : s ∈ Ioo 0 S) (x : Plane) :
    IntegrableOn (fun r => heat (s - r) (fun y => gaussSource A φ (r, y)) x) (Ioo 0 s) := by
  have hs0 : 0 < s := hs.1
  obtain ⟨K, hK0, hK⟩ := exists_norm_gaussSource_le hS h hF
  obtain ⟨M, hM, hb⟩ := h.bound_Dφ
  have hMM : (2 * M ^ 2 : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hM)
  set L : ℝ := (2 * M ^ 2).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hm : AEStronglyMeasurable (fun r => heat (s - r) (fun y => gaussSource A φ (r, y)) x)
      (volume.restrict (Ioo 0 s)) := by
    have hm : AEStronglyMeasurable
        (fun q : ℝ × Plane => heatKernel (s - q.1) (x - q.2) • gaussSource A φ q)
        ((volume.restrict (Ioo 0 s)).prod (volume : Measure Plane)) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), Measure.prod_restrict,
        ← Measure.volume_eq_prod]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
      have hNc : ContinuousOn (gaussSource A φ) (Ioo 0 s ×ˢ univ) :=
        (contDiffOn_gaussSource h).continuousOn.mono
          (prod_mono (Ioo_subset_Ioo_right hs.2.le) Subset.rfl)
      refine ContinuousOn.smul (f := fun q : ℝ × Plane => heatKernel (s - q.1) (x - q.2))
        ?_ hNc
      intro q hq
      have h1 : 0 < s - q.1 := sub_pos.2 hq.1.2
      refine ContinuousAt.continuousWithinAt ?_
      have h2 : ContinuousAt (fun p : ℝ × Plane => heatKernel p.1 p.2) (s - q.1, x - q.2) :=
        contDiffOn_heatKernel.continuousOn.continuousAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨h1, mem_univ _⟩)
      exact h2.comp (f := fun q : ℝ × Plane => (s - q.1, x - q.2))
        (by fun_prop : Continuous fun q : ℝ × Plane => (s - q.1, x - q.2)).continuousAt
    exact hm.integral_prod_right'
  refine IntegrableOn.of_bound measure_Ioo_lt_top hm ((s / 2)⁻¹ * L + 2 * K / s) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_
  have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs.2⟩
  have ht : 0 < s - r := sub_pos.2 hr.2
  rcases le_or_gt r (s / 2) with hr2 | hr2
  · have h1 := norm_heat_le_of_memLp ht le_rfl (memLp_one_gaussSource_slice h hrS) x
    rw [show (-((1 : ℝ≥0∞)⁻¹).toReal) = -1 by simp, Real.rpow_neg_one] at h1
    have h2 : (eLpNorm (fun y => gaussSource A φ (r, y)) 1 volume).toReal ≤ L := by
      refine ENNReal.toReal_mono hMM ?_
      rw [eLpNorm_one_eq_lintegral_eNorm
        (continuous_gaussSource_slice h hrS).aestronglyMeasurable]
      exact lintegral_gaussSource_slice_le h hrS (hb r hrS)
    have h3 : (s - r)⁻¹ ≤ (s / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith only [hr2])
    refine h1.trans ((mul_le_mul h3 h2 ENNReal.toReal_nonneg (by positivity)).trans ?_)
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg zero_le_two hK0) hs0.le)
  · have h1 : ∀ y, ‖gaussSource A φ (r, y)‖ ≤ 2 * K / s := by
      intro y
      refine (hK r hrS y).trans ?_
      rw [div_le_div_iff₀ hr.1 hs0]
      nlinarith only [hr2, hK0]
    refine (norm_heat_le_of_bound ht (Eventually.of_forall h1) x).trans ?_
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) hL0)

/-- `δ|𝐃φ|²` in `L²(ℝ²)` at one heat-time, by Hölder. -/
private lemma gd_source_le {X' : FEConfig} {A' : HPlane → HPlane →L[ℝ] ℝ} {φ' : HPlane → ℂ}
    (h : IsCaloricFlow S X A φ) (h' : IsCaloricFlow S X' A' φ') {r : ℝ} (hr : r ∈ Ioo 0 S) :
    eLpNorm (fun x : Plane => gaussSource A φ (r, x) - gaussSource A' φ' (r, x)) 2 volume ≤
      ((∑ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) ⊤ volume) +
          ∑ j, eLpNorm (fun x : Plane => covD A' (ex j) φ' (r, x)) ⊤ volume) *
        ∑ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x) - covD A' (ex j) φ' (r, x))
          2 volume := by
  have hu : ∀ j : Fin 2, Continuous fun x : Plane => covD A (ex j) φ (r, x) := fun j =>
    continuous_slice_of_continuousOn_slab (contDiffOn_covD_flow h j).continuousOn hr
  have hv : ∀ j : Fin 2, Continuous fun x : Plane => covD A' (ex j) φ' (r, x) := fun j =>
    continuous_slice_of_continuousOn_slab (contDiffOn_covD_flow h' j).continuousOn hr
  set g : Fin 2 → Plane → ℝ := fun j x =>
    (‖covD A (ex j) φ (r, x)‖ + ‖covD A' (ex j) φ' (r, x)‖) *
      ‖covD A (ex j) φ (r, x) - covD A' (ex j) φ' (r, x)‖ with hg
  have hgc : ∀ j, Continuous (g j) := fun j =>
    ((hu j).norm.add (hv j).norm).mul ((hu j).sub (hv j)).norm
  have h1 : eLpNorm (fun x : Plane => gaussSource A φ (r, x) - gaussSource A' φ' (r, x)) 2 volume
      ≤ eLpNorm (∑ j, g j) 2 volume := by
    refine eLpNorm_mono_ae ((continuous_gaussSource_slice h hr).sub
      (continuous_gaussSource_slice h' hr)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h0 : ∀ j, 0 ≤ g j x := fun j => by simp only [hg]; positivity
    rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => h0 j), gaussSource,
      gaussSource, ← Complex.ofReal_sub, Complex.norm_real, ← Finset.sum_sub_distrib,
      Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine h1.trans ((eLpNorm_sum_le one_le_two).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hd : Continuous fun x : Plane =>
      covD A (ex j) φ (r, x) - covD A' (ex j) φ' (r, x) := (hu j).sub (hv j)
  have h2 : eLpNorm (g j) 2 volume ≤
      eLpNorm (fun x => ‖covD A (ex j) φ (r, x)‖ + ‖covD A' (ex j) φ' (r, x)‖) ⊤ volume *
        eLpNorm (fun x => ‖covD A (ex j) φ (r, x) - covD A' (ex j) φ' (r, x)‖) 2 volume :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2
      (((hu j).norm.add (hv j).norm).aestronglyMeasurable)
  rw [eLpNorm_norm _ hd.aestronglyMeasurable] at h2
  refine h2.trans (mul_le_mul_left ?_ _)
  have h3 := eLpNorm_add_le (μ := volume) (p := ⊤)
    (f := fun x => ‖covD A (ex j) φ (r, x)‖) (g := fun x => ‖covD A' (ex j) φ' (r, x)‖) le_top
  rw [eLpNorm_norm _ (hu j).aestronglyMeasurable,
    eLpNorm_norm _ (hv j).aestronglyMeasurable] at h3
  exact h3.trans (add_le_add
    (Finset.single_le_sum (f := fun j => eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) ⊤
      volume) (fun _ _ => zero_le) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun j => eLpNorm (fun x : Plane => covD A' (ex j) φ' (r, x)) ⊤
      volume) (fun _ _ => zero_le) (Finset.mem_univ j)))

/-- `δG` solves the heat equation with source `δ|𝐃φ|²`. -/
private lemma gd_parOp_eq {X' : FEConfig} {A' : HPlane → HPlane →L[ℝ] ℝ} {φ' : HPlane → ℂ}
    (h : IsCaloricFlow S X A φ) (h' : IsCaloricFlow S X' A' φ') {z : HPlane}
    (hz : z ∈ slab S) :
    parOp 0 (fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ)) z =
      gaussSource A φ z - gaussSource A' φ' z := by
  set U : HPlane → ℂ := fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ) with hUdef
  have hdiff : ∀ {w : HPlane}, w ∈ slab S →
      DifferentiableAt ℝ (fun z => gaussField A φ z - gaussField A' φ' z) w := fun {w} hw =>
    (((contDiffOn_gaussField h).sub (contDiffOn_gaussField h')).contDiffAt
      ((isOpen_slab S).mem_nhds hw)).differentiableAt (by simp)
  have hfd : ∀ w ∈ slab S, ∀ v : HPlane, fderiv ℝ U w v =
      ((fderiv ℝ (gaussField A φ) w v - fderiv ℝ (gaussField A' φ') w v : ℝ) : ℂ) := by
    intro w hw v
    have e : U = Complex.ofRealCLM ∘ fun z => gaussField A φ z - gaussField A' φ' z := rfl
    have d1 : DifferentiableAt ℝ (gaussField A φ) w :=
      ((contDiffOn_gaussField h).contDiffAt ((isOpen_slab S).mem_nhds hw)).differentiableAt
        (by simp)
    have d2 : DifferentiableAt ℝ (gaussField A' φ') w :=
      ((contDiffOn_gaussField h').contDiffAt ((isOpen_slab S).mem_nhds hw)).differentiableAt
        (by simp)
    rw [e, (Complex.ofRealCLM.hasFDerivAt.comp w (hdiff hw).hasFDerivAt).fderiv,
      fderiv_fun_sub d1 d2]
    rfl
  have hcov : ∀ (v : HPlane) (F : HPlane → ℂ), covD 0 v F = fun w => fderiv ℝ F w v :=
    fun v F => by funext w; simp [covD]
  have hsec : ∀ j : Fin 2, fderiv ℝ (fun w => fderiv ℝ U w (ex j)) z (ex j) =
      ((fderiv ℝ (fun w => fderiv ℝ (gaussField A φ) w (ex j)) z (ex j) -
        fderiv ℝ (fun w => fderiv ℝ (gaussField A' φ') w (ex j)) z (ex j) : ℝ) : ℂ) := by
    intro j
    have d1 : ∀ (G : HPlane → ℝ), ContDiffOn ℝ ∞ G (slab S) →
        DifferentiableAt ℝ (fun w => fderiv ℝ G w (ex j)) z := by
      intro G hG
      have h0 : ContDiffAt ℝ 2 G z :=
        (contDiffOn_infty.1 hG 2).contDiffAt ((isOpen_slab S).mem_nhds hz)
      have h2 : ContDiffAt ℝ 1 (fderiv ℝ G) z := h0.fderiv_right (le_of_eq one_add_one_eq_two)
      exact (h2.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
    have h1 := d1 _ (contDiffOn_gaussField h)
    have h2 := d1 _ (contDiffOn_gaussField h')
    have e : (fun w => fderiv ℝ U w (ex j)) =ᶠ[𝓝 z] Complex.ofRealCLM ∘ fun w =>
        fderiv ℝ (gaussField A φ) w (ex j) - fderiv ℝ (gaussField A' φ') w (ex j) := by
      filter_upwards [(isOpen_slab S).mem_nhds hz] with w hw
      exact hfd w hw (ex j)
    rw [e.fderiv_eq,
      (Complex.ofRealCLM.hasFDerivAt.comp z (h1.fun_sub h2).hasFDerivAt).fderiv,
      fderiv_fun_sub h1 h2]
    rfl
  have e1 := heat_gaussField h.ym h.smooth h.eq hz
  have e2 := heat_gaussField h'.ym h'.smooth h'.eq hz
  rw [parOp, covLap]
  simp only [hcov]
  rw [hfd z hz, Finset.sum_congr rfl fun j _ => hsec j, ← Complex.ofReal_sum,
    ← Complex.ofReal_sub, Finset.sum_sub_distrib]
  simp only [gaussSource, ← Complex.ofReal_sub]
  congr 1
  rw [← e1, ← e2]
  simp only [lap]
  ring

/-- `∫_0^S ‖δ|𝐃φ|²‖₂ ds ≤ Cs (D + D') ‖δ(s^{1/2}𝐃)φ‖`, by Hölder and Strichartz. -/
private lemma gd_lintegral_source_le {Cs : ℝ≥0} {X' : FEConfig}
    {A' : HPlane → HPlane →L[ℝ] ℝ} {φ' : HPlane → ℂ}
    (h : IsCaloricFlow S X A φ) (h' : IsCaloricFlow S X' A' φ')
    (hD : scaleNorm (Ioo 0 S) 2 (parNorm A (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ) ≤
      Cs * ∑ j, eLpNorm (X.Dφ j) 2 volume)
    (hD' : scaleNorm (Ioo 0 S) 2 (parNorm A' (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ') ≤
      Cs * ∑ j, eLpNorm (X'.Dφ j) 2 volume) :
    ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane =>
        gaussSource A φ (r, x) - gaussSource A' φ' (r, x)) 2 volume ≤
      Cs * (∑ j, eLpNorm (X.Dφ j) 2 volume + ∑ j, eLpNorm (X'.Dφ j) 2 volume) *
        scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 1 2 φ φ') := by
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume
  set D' := ∑ j, eLpNorm (X'.Dφ j) 2 volume
  set N : HPlane → ℂ := fun z => gaussSource A φ z - gaussSource A' φ' z with hNdef
  set a : ℝ → ℝ≥0∞ := parNorm A (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ with ha
  set a' : ℝ → ℝ≥0∞ := parNorm A' (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ' with ha'
  set d : ℝ → ℝ≥0∞ := parNormDiff A A' 0 1 2 φ φ' with hd
  have ham : AEMeasurable a (volume.restrict (Ioo 0 S)) :=
    aemeasurable_parNorm h.ym.smooth h.smooth _ _ _
  have ham' : AEMeasurable a' (volume.restrict (Ioo 0 S)) :=
    aemeasurable_parNorm h'.ym.smooth h'.smooth _ _ _
  have hdm : AEMeasurable d (volume.restrict (Ioo 0 S)) :=
    aemeasurable_parNormDiff h.ym.smooth h'.ym.smooth h.smooth h'.smooth _ _ _
  set n : ℝ → ℝ≥0∞ := fun r => eLpNorm (fun x : Plane => N (r, x)) 2 volume with hn
  have hNle : ∀ r ∈ Ioo 0 S, n r ≤ ((a r + a' r) * d r) * ENNReal.ofReal r⁻¹ := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have he : (-((⊤ : ℝ≥0∞)⁻¹).toReal) + 1 / 2 = 1 / 2 := by simp
    refine (gd_source_le h h' hr).trans_eq ?_
    rw [ha, ha', hd, parNorm_one, parNorm_one, parNormDiff_one_order, he, zero_add,
      ← mul_add]
    have h1 : ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * ENNReal.ofReal (r ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal r⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add hr0]
      norm_num [hr0.ne']
    conv_lhs => rw [← one_mul (_ * _), ← h1]
    ring
  set I : ℝ≥0∞ := ∫⁻ r in Ioo 0 S, n r with hI
  change I ≤ Cs * (D + D') * scaleNorm (Ioo 0 S) 2 d
  have hm : AEMeasurable (fun r => (a r + a' r) * d r) (volume.restrict (Ioo 0 S)) :=
    (ham.add ham').mul hdm
  calc I ≤ ∫⁻ r in Ioo 0 S, ((a r + a' r) * d r) * ENNReal.ofReal r⁻¹ :=
        setLIntegral_mono' measurableSet_Ioo hNle
    _ = scaleNorm (Ioo 0 S) 1 (fun r => (a r + a' r) * d r) := (scaleNorm_one_eq hm).symm
    _ ≤ scaleNorm (Ioo 0 S) 2 (fun r => a r + a' r) * scaleNorm (Ioo 0 S) 2 d :=
        scaleNorm_one_mul_le (ham.add ham') hdm
    _ ≤ (Cs * D + Cs * D') * scaleNorm (Ioo 0 S) 2 d := by
        gcongr
        exact (scaleNorm_add_le one_le_two _ _).trans
          (add_le_add hD hD')
    _ = _ := by rw [mul_add]

/-- `∫_0^S ‖δ|𝐃φ|²‖₂ ds` is finite: the integrand is `O(s^{-1/2})`. -/
private lemma gd_lintegral_source_ne_top (hS : 0 < S) {X' : FEConfig}
    {A' : HPlane → HPlane →L[ℝ] ℝ} {φ' : HPlane → ℂ}
    (h : IsCaloricFlow S X A φ) (h' : IsCaloricFlow S X' A' φ')
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)))
    (hF' : eLpNorm X'.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) :
    ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane =>
        gaussSource A φ (r, x) - gaussSource A' φ' (r, x)) 2 volume ≠ ⊤ := by
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set D' := ∑ j, eLpNorm (X'.Dφ j) 2 volume with hD'
  set n : ℝ → ℝ≥0∞ := fun r => eLpNorm (fun x : Plane =>
    gaussSource A φ (r, x) - gaussSource A' φ' (r, x)) 2 volume with hn
  change ∫⁻ r in Ioo 0 S, n r ≠ ⊤
  obtain ⟨Cp, hCp⟩ := exists_enorm_covD_le
  obtain ⟨M, hM, hb⟩ := h.bound_Dφ
  obtain ⟨M', hM', hb'⟩ := h'.bound_Dφ
  set K : ℝ≥0∞ := (∑ _j : Fin 2, (Cp : ℝ≥0∞) * D + ∑ _j : Fin 2, (Cp : ℝ≥0∞) * D') *
    ∑ _j : Fin 2, (M + M') with hK
  have hKt : K ≠ ⊤ := by
    have h1 : (Cp : ℝ≥0∞) * D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top X.dNorm_ne_top
    have h2 : (Cp : ℝ≥0∞) * D' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top X'.dNorm_ne_top
    refine ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) ?_
    · exact ENNReal.sum_ne_top.2 fun _ _ => h1
    · exact ENNReal.sum_ne_top.2 fun _ _ => h2
    · exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.add_ne_top.2 ⟨hM, hM'⟩
  have h1 : ∀ r ∈ Ioo 0 S, n r ≤ K * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
    intro r hr
    have hu : ∀ j : Fin 2, Continuous fun x : Plane => covD A (ex j) φ (r, x) := fun j =>
      continuous_slice_of_continuousOn_slab (contDiffOn_covD_flow h j).continuousOn hr
    have hv : ∀ j : Fin 2, Continuous fun x : Plane => covD A' (ex j) φ' (r, x) := fun j =>
      continuous_slice_of_continuousOn_slab (contDiffOn_covD_flow h' j).continuousOn hr
    have hsup : ∀ (Y : FEConfig) (B : HPlane → HPlane →L[ℝ] ℝ) (ψ : HPlane → ℂ),
        IsCaloricFlow S Y B ψ → eLpNorm Y.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
        ∀ j, eLpNorm (fun x : Plane => covD B (ex j) ψ (r, x)) ⊤ volume ≤
          Cp * (∑ j, eLpNorm (Y.Dφ j) 2 volume) * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
      intro Y B ψ hf hFY j
      have hc : Continuous fun x : Plane => covD B (ex j) ψ (r, x) :=
        continuous_slice_of_continuousOn_slab (contDiffOn_covD_flow hf j).continuousOn hr
      rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
      exact essSup_le_of_ae_le _
        (Eventually.of_forall fun x => hCp S Y B ψ hS hf hFY r hr j x)
    refine (gd_source_le h h' hr).trans ?_
    rw [hK, mul_right_comm]
    refine mul_le_mul' ?_ (Finset.sum_le_sum fun j _ =>
      (eLpNorm_sub_le one_le_two).trans (add_le_add (hb r hr j) (hb' r hr j)))
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    exact add_le_add (Finset.sum_le_sum fun j _ => hsup X A φ h hF j)
      (Finset.sum_le_sum fun j _ => hsup X' A' φ' h' hF' j)
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioo h1)
  rw [lintegral_const_mul' _ _ hKt]
  refine ENNReal.mul_ne_top hKt ?_
  have hint : IntegrableOn (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) (Ioo 0 S) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hS).2 (by norm_num)
  exact hint.lintegral_lt_top.ne

/-- `‖δG(s) - e^{sΔ}δḠ‖₂ ≤ ∫_0^s ‖δ|𝐃φ|²‖₂`, by the Duhamel formula. -/
private lemma gd_eLpNorm_sub_heat_le (hS : 0 < S) {X' : FEConfig}
    {A' : HPlane → HPlane →L[ℝ] ℝ} {φ' : HPlane → ℂ}
    (h : IsCaloricFlow S X A φ) (h' : IsCaloricFlow S X' A' φ')
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)))
    (hF' : eLpNorm X'.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) {s : ℝ}
    (hs : s ∈ Ioo 0 S) :
    eLpNorm (fun x => ((gaussField A φ (s, x) - gaussField A' φ' (s, x) : ℝ) : ℂ) -
        heat s (fun x => ((X.G x - X'.G x : ℝ) : ℂ)) x) 2 volume ≤
      ∫⁻ r in Ioo 0 s, eLpNorm (fun x : Plane =>
        gaussSource A φ (r, x) - gaussSource A' φ' (r, x)) 2 volume := by
  set U : HPlane → ℂ := fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ) with hUdef
  set N : HPlane → ℂ := fun z => gaussSource A φ z - gaussSource A' φ' z with hNdef
  set U₀ : Plane → ℂ := fun x => ((X.G x - X'.G x : ℝ) : ℂ) with hU₀def
  change eLpNorm (fun x => U (s, x) - heat s U₀ x) 2 volume ≤
    ∫⁻ r in Ioo 0 s, eLpNorm (fun x : Plane => N (r, x)) 2 volume
  have hUe : U = fun z => gaussC A φ z - gaussC A' φ' z := by
    funext z; simp [hUdef, gaussC]
  have hUs : ContDiffOn ℝ ∞ U (slab S) := by
    rw [hUe]; exact (contDiffOn_gaussC h).sub (contDiffOn_gaussC h')
  have hNc : ContinuousOn N (slab S) :=
    (contDiffOn_gaussSource h).continuousOn.sub (contDiffOn_gaussSource h').continuousOn
  have hU₀ : MemLp U₀ 2 volume := (X.memLp_G_two.sub X'.memLp_G_two).ofReal
  have hadmG : HeatAdm (fun x => (X.G x : ℂ)) := heatAdm_of_memLp le_top X.memLp_G_top.ofReal
  have hadmG' : HeatAdm (fun x => (X'.G x : ℂ)) := heatAdm_of_memLp le_top X'.memLp_G_top.ofReal
  have hheat : ∀ s, 0 < s → ∀ x, heat s U₀ x =
      heat s (fun y => (X.G y : ℂ)) x - heat s (fun y => (X'.G y : ℂ)) x := by
    intro s hs x
    have e : U₀ = fun y => (X.G y : ℂ) - (X'.G y : ℂ) := by
      funext y; simp [hU₀def]
    rw [e]
    exact heat_sub hadmG hadmG' hs x
  have hadm0 : HeatAdm U₀ := heatAdm_of_memLp one_le_two hU₀
  have hc : Continuous fun x => U (s, x) - heat s U₀ x :=
    (continuous_slice_of_continuousOn_slab hUs.continuousOn hs).sub (continuous_heat hadm0 hs.1)
  refine eLpNorm_le_lintegral_of_eq_duhamel hs hNc hc fun x => ?_
  have hz : ((s, x) : HPlane) ∈ slab S := ⟨hs, mem_univ _⟩
  have k1 : gaussC A φ (s, x) = heat s (fun y => (X.G y : ℂ)) x +
      duhamel (gaussSource A φ) (s, x) := gaussField_eq_duhamel hS h hF hz
  have k2 : gaussC A' φ' (s, x) = heat s (fun y => (X'.G y : ℂ)) x +
      duhamel (gaussSource A' φ') (s, x) := gaussField_eq_duhamel hS h' hF' hz
  have e1 : (∫ r in Ioo 0 s, heat (s - r) (fun y => N (r, y)) x) =
      duhamel (gaussSource A φ) (s, x) - duhamel (gaussSource A' φ') (s, x) := by
    change _ = (∫ r in Ioo 0 s, heat (s - r) (fun y => gaussSource A φ (r, y)) x) -
      ∫ r in Ioo 0 s, heat (s - r) (fun y => gaussSource A' φ' (r, y)) x
    rw [← integral_sub (gd_integrableOn hS h hF hs x) (gd_integrableOn hS h' hF' hs x)]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs.2⟩
    exact heat_sub
      (heatAdm_of_memLp le_rfl (memLp_one_gaussSource_slice h hrS))
      (heatAdm_of_memLp le_rfl (memLp_one_gaussSource_slice h' hrS)) (sub_pos.2 hr.2) x
  rw [e1, hheat s hs.1, hUe]
  change gaussC A φ (s, x) - gaussC A' φ' (s, x) - _ = _
  rw [k1, k2]
  ring

/-- If `‖U(s) - e^{sΔ}U₀‖₂ ≤ ∫_0^s n` and `∫_0^S n` is finite, then `U ∈ L²((0, S) × ℝ²)`. -/
private lemma gd_memLp_slab {U : HPlane → ℂ} {U₀ : Plane → ℂ} {n : ℝ → ℝ≥0∞}
    (hUs : ContinuousOn U (slab S)) (hU₀ : MemLp U₀ 2 volume)
    (hIfin : ∫⁻ r in Ioo 0 S, n r ≠ ⊤)
    (hW : ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x => U (s, x) - heat s U₀ x) 2 volume ≤ ∫⁻ r in Ioo 0 s, n r) :
    MemLp U 2 (volume.restrict (slab S)) := by
  set I : ℝ≥0∞ := ∫⁻ r in Ioo 0 S, n r with hI
  have hUm : AEStronglyMeasurable U (volume.restrict (slab S) : Measure HPlane) :=
    aestronglyMeasurable_of_continuousOn_slab hUs
  set M : ℝ≥0∞ := eLpNorm U₀ 2 volume + I with hM
  have hMt : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hU₀.eLpNorm_ne_top, hIfin⟩
  have hbound : ∀ s ∈ Ioo 0 S, eLpNorm (fun x => U (s, x)) 2 volume ≤ M := by
    intro s hs
    have e1 : (fun x => U (s, x)) = heat s U₀ + fun x => U (s, x) - heat s U₀ x := by
      funext x; simp
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add
      (eLpNorm_heat_le_self hU₀.aestronglyMeasurable hs.1 one_le_two) ?_)
    exact (hW s hs).trans (lintegral_mono_set (Ioo_subset_Ioo_right hs.2.le))
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  have h2 : eLpNorm U 2 (volume.restrict (slab S) : Measure HPlane) ^ 2 < ⊤ := by
    rw [eLpNorm_two_sq hUm]
    rw [volume_restrict_slab] at hUm ⊢
    rw [lintegral_prod _ (hUm.eNorm.pow_const 2)]
    refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ => M ^ 2) fun s hs => ?_).trans_lt
      ?_
    · have hc : Continuous fun x => U (s, x) :=
        continuous_slice_of_continuousOn_slab hUs hs
      rw [← eLpNorm_two_sq hc.aestronglyMeasurable]
      exact (ENNReal.pow_le_pow_left_iff two_ne_zero).2 (hbound s hs)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hMt.lt_top) measure_Ioo_lt_top
  exact (ENNReal.pow_lt_top_iff.1 h2).resolve_right two_ne_zero

/-- Under the same bound, `U(s) → U₀` in `L²_loc` as `s → 0`. -/
private lemma gd_hasTrace (hS : 0 < S) {U : HPlane → ℂ} {U₀ : Plane → ℂ} {n : ℝ → ℝ≥0∞}
    (hU₀ : MemLp U₀ 2 volume) (hIfin : ∫⁻ r in Ioo 0 S, n r ≠ ⊤)
    (hW : ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x => U (s, x) - heat s U₀ x) 2 volume ≤ ∫⁻ r in Ioo 0 s, n r) :
    HasTrace 2 U U₀ := by
  intro K _
  have h1 : Tendsto (fun s : ℝ => ∫⁻ r in Ioo 0 s, n r) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => (volume.restrict (Ioo 0 S)) (Ioo 0 s)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => 0)
        (h := fun s => ENNReal.ofReal s) tendsto_const_nhds ?_ (fun _ => zero_le) fun s => ?_
      · have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      · exact (Measure.restrict_apply_le _ _).trans (by rw [Real.volume_Ioo, sub_zero])
    refine (tendsto_setLIntegral_zero hIfin h2).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo_right hs.2.le)]
  have hlim := h1.add (tendsto_eLpNorm_heat_sub hU₀)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  have e1 : (fun x => U (s, x) - U₀ x) =
      (fun x => U (s, x) - heat s U₀ x) + (heat s U₀ - U₀) := by
    funext x; simp
  rw [e1]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hW s hs)
  · exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- `‖s δ|𝐃φ|²‖_{L¹_{ds/s} L²} = ∫_0^S ‖δ|𝐃φ|²‖₂ ds`. -/
private lemma gd_scaleNorm_source {X' : FEConfig} {A' : HPlane → HPlane →L[ℝ] ℝ} {φ' : HPlane → ℂ}
    (h : IsCaloricFlow S X A φ) (h' : IsCaloricFlow S X' A' φ') :
    scaleNorm (Ioo 0 S) 1 (parNorm 0 1 0 2 fun z => gaussSource A φ z - gaussSource A' φ' z) =
      ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane =>
        gaussSource A φ (r, x) - gaussSource A' φ' (r, x)) 2 volume := by
  set N : HPlane → ℂ := fun z => gaussSource A φ z - gaussSource A' φ' z with hNdef
  set n : ℝ → ℝ≥0∞ := fun r => eLpNorm (fun x : Plane => N (r, x)) 2 volume with hn
  have hA0 : ContDiffOn ℝ ∞ (0 : HPlane → HPlane →L[ℝ] ℝ) (slab S) := contDiffOn_const
  have hpn : ∀ r, parNorm 0 1 0 2 N r = ENNReal.ofReal r * n r := by
    intro r
    simp [parNorm, hn]
  have hnm : AEMeasurable (parNorm 0 1 0 2 N) (volume.restrict (Ioo 0 S)) := by
    have hNs : ContDiffOn ℝ ∞ N (slab S) :=
      (contDiffOn_gaussSource h).sub (contDiffOn_gaussSource h')
    exact aemeasurable_parNorm hA0 hNs _ _ _
  rw [scaleNorm_one_eq hnm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := hr.1
  simp only [hpn]
  rw [mul_right_comm, ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne',
    ENNReal.ofReal_one, one_mul]

/-- The `L²` norm of a slice of `δG`, read through its complex version. -/
private lemma gd_parNorm_zero_eq (A A' : HPlane → HPlane →L[ℝ] ℝ) (φ φ' : HPlane → ℂ) (s : ℝ) :
    parNorm 0 0 0 2 (fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ)) s =
      eLpNorm (fun x : Plane => gaussField A φ (s, x) - gaussField A' φ' (s, x)) 2 volume := by
  set U : HPlane → ℂ := fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ) with hUdef
  have h1 : parNorm 0 0 0 2 U s = eLpNorm (fun x : Plane => U (s, x)) 2 volume := by
    simp [parNorm]
  rw [h1]
  by_cases hm : AEStronglyMeasurable
      (fun x : Plane => gaussField A φ (s, x) - gaussField A' φ' (s, x)) volume
  · exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hm
      (Eventually.of_forall fun y => Complex.norm_real _)
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, eLpNorm_of_not_aestronglyMeasurable]
    intro hc
    exact hm (Complex.continuous_re.comp_aestronglyMeasurable hc)

/-- The supremum over `(0, S]` is bounded by the one over `(0, S)`, both flows being defined on a
slightly longer interval. -/
private lemma gd_supNorm_Ioc_le (hS : 0 < S) {T T' : ℝ} {X' : FEConfig}
    {A' : HPlane → HPlane →L[ℝ] ℝ} {φ' : HPlane → ℂ} (hT : S < T) (hT' : S < T')
    (hfT : IsCaloricFlow T X A φ) (hfT' : IsCaloricFlow T' X' A' φ') :
    supNorm (Ioc 0 S) (fun s =>
        eLpNorm (fun x : Plane => gaussField A φ (s, x) - gaussField A' φ' (s, x)) 2 volume) ≤
      supNorm (Ioo 0 S)
        (parNorm 0 0 0 2 fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ)) := by
  have hlt : ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x : Plane => gaussField A φ (s, x) - gaussField A' φ' (s, x)) 2 volume ≤
        supNorm (Ioo 0 S)
          (parNorm 0 0 0 2 fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ)) :=
      fun s hs => by
    rw [← gd_parNorm_zero_eq]; exact le_supNorm hs
  refine supNorm_le fun s hs => ?_
  rcases hs.2.lt_or_eq with hlt' | rfl
  · exact hlt s ⟨hs.1, hlt'⟩
  · have hT0 : s < min T T' := lt_min hT hT'
    have hc : ContinuousOn (fun z => gaussField A φ z - gaussField A' φ' z)
        (slab (min T T')) :=
      ((contDiffOn_gaussField (hfT.mono (min_le_left _ _))).sub
        (contDiffOn_gaussField (hfT'.mono (min_le_right _ _)))).continuousOn
    exact eLpNorm_slice_le_of_Ioo hS hT0 hc hlt

/-- Gauss tension field difference bound (`eq:gauss-diff`). The gradients of both configurations
appear. -/
theorem gauss_diff : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X X' : FEConfig) (A A' : HConn)
    (φ φ' : HPlane → ℂ), 0 < lam → IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' →
    supNorm (Ioc 0 S) (fun s =>
        eLpNorm (fun x : Plane => gaussField A φ (s, x) - gaussField A' φ' (s, x)) 2 volume) +
      scaleNorm (Ioo 0 S) 2
        (parNorm 0 0 1 2 (fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ))) ≤
      C * (eLpNorm (fun x => X.G x - X'.G x) 2 volume +
        (∑ j, eLpNorm (X.Dφ j) 2 volume + ∑ j, eLpNorm (X'.Dφ j) 2 volume) *
          scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 1 2 φ φ')) := by
  obtain ⟨C0, hC0⟩ := parabolic_energy
  obtain ⟨Cs, hCs⟩ := covD_strichartz (p := ⊤) ENNReal.ofNat_lt_top
  refine ⟨2 * C0 * (1 + Cs), fun lam S X X' A A' φ φ' hlam hE hE' => ?_⟩
  -- basic facts
  have hS : 0 < S := by
    by_contra hc
    have h1 := hE.mem
    rw [MemE, ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by norm_num)
      (not_lt.1 hc))] at h1
    exact not_lt_zero h1
  have hF := (MemE.bounds le_rfl hlam hS hE.mem).2.1
  have hF' := (MemE.bounds le_rfl hlam hS hE'.mem).2.1
  obtain ⟨T, hT, hfT⟩ := hE.flow
  obtain ⟨T', hT', hfT'⟩ := hE'.flow
  have h := hfT.mono hT.le
  have h' := hfT'.mono hT'.le
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set D' := ∑ j, eLpNorm (X'.Dφ j) 2 volume with hD'
  set U : HPlane → ℂ := fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ) with hUdef
  set N : HPlane → ℂ := fun z => gaussSource A φ z - gaussSource A' φ' z with hNdef
  set U₀ : Plane → ℂ := fun x => ((X.G x - X'.G x : ℝ) : ℂ) with hU₀def
  have hUs : ContDiffOn ℝ ∞ U (slab S) := by
    have hUe : U = fun z => gaussC A φ z - gaussC A' φ' z := by
      funext z; simp [hUdef, gaussC]
    rw [hUe]; exact (contDiffOn_gaussC h).sub (contDiffOn_gaussC h')
  have hU₀ : MemLp U₀ 2 volume := (X.memLp_G_two.sub X'.memLp_G_two).ofReal
  have hU₀n : eLpNorm U₀ 2 volume = eLpNorm (fun x => X.G x - X'.G x) 2 volume :=
    eLpNorm_congr_norm_ae hU₀.aestronglyMeasurable
      (X.memLp_G_two.sub X'.memLp_G_two).aestronglyMeasurable
      (Eventually.of_forall fun y => Complex.norm_real _)
  -- Step 1: the equation `(∂_s - Δ) δG = δ|𝐃φ|²`
  have heq : ∀ z ∈ slab S, parOp 0 U z = N z := fun z hz => gd_parOp_eq h h' hz
  -- Step 2: the source is integrable in heat-time
  set I : ℝ≥0∞ := ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane => N (r, x)) 2 volume with hI
  set Z := scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 1 2 φ φ') with hZ
  have hIle : I ≤ Cs * (D + D') * Z :=
    gd_lintegral_source_le h h' (hCs S X A φ hS h hF) (hCs S X' A' φ' hS h' hF')
  have hIfin : I ≠ ⊤ := gd_lintegral_source_ne_top hS h h' hF hF'
  -- Step 3: the Duhamel part gives `δG ∈ L²` with trace `δḠ`
  have hW : ∀ s ∈ Ioo 0 S, eLpNorm (fun x => U (s, x) - heat s U₀ x) 2 volume ≤
      ∫⁻ r in Ioo 0 s, eLpNorm (fun x : Plane => N (r, x)) 2 volume :=
    fun s hs => gd_eLpNorm_sub_heat_le hS h h' hF hF' hs
  have hUmem : MemLp U 2 (volume.restrict (slab S)) :=
    gd_memLp_slab hUs.continuousOn hU₀ hIfin hW
  have htr : HasTrace 2 U U₀ := gd_hasTrace hS hU₀ hIfin hW
  -- Step 4: the parabolic energy estimate
  have key := hC0 S 0 U N U₀ contDiffOn_const hUs heq hUmem htr
  set Y := eLpNorm (fun x => X.G x - X'.G x) 2 volume with hY
  have hsrc : scaleNorm (Ioo 0 S) 1 (parNorm 0 1 0 2 N) = I := gd_scaleNorm_source h h'
  rw [hsrc, hU₀n] at key
  -- Step 5: conclusion
  refine (add_le_add (gd_supNorm_Ioc_le hS hT hT' hfT hfT') le_rfl).trans ?_
  have key2 : supNorm (Ioo 0 S) (parNorm 0 0 0 2 U) +
      scaleNorm (Ioo 0 S) 2 (parNorm 0 0 1 2 U) ≤ C0 * (Y + I) := key
  refine key2.trans ?_
  have h2 : Y + I ≤ (1 + Cs) * (Y + (D + D') * Z) := by
    calc Y + I ≤ Y + Cs * (D + D') * Z := add_le_add le_rfl hIle
      _ ≤ (Y + Cs * (D + D') * Z) + (Cs * Y + (D + D') * Z) := le_self_add
      _ = _ := by ring
  calc (C0 : ℝ≥0∞) * (Y + I) ≤ C0 * ((1 + Cs) * (Y + (D + D') * Z)) := mul_le_mul_right h2 _
    _ ≤ 2 * (C0 * ((1 + Cs) * (Y + (D + D') * Z))) :=
        le_mul_of_one_le_left' one_le_two
    _ = _ := by push_cast; ring

end Magnetic
