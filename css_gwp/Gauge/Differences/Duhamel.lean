module

public import css_gwp.Magnetic.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import css_gwp.Caloric.Orthogonality.Schur
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# An `L²` bound for an integral in heat-time

If `|∫ w(r) w(r') dx| ≤ α(r) γ(r')` for `r < r'`, then `‖∫ w dr‖²_{L²}` is controlled by
`‖r^{1/2} α‖ ‖r^{3/2} γ‖`, the norms being in `L²_{dr/r}` (Schur's test).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

public section

namespace Magnetic.GaugeDiff

/-- The `L²` norm of `∫_s^S w(r) dr` in terms of the correlations of `w`. -/
private theorem sq_eLpNorm_integral_le {s S : ℝ} (hsS : s ≤ S) {w : ℝ → Plane → ℝ}
    (hw : Continuous (Function.uncurry w)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hwM : ∀ r ∈ Ioo s S, eLpNorm (w r) 2 volume ≤ M) {α γ : ℝ → ℝ≥0∞} (hα : Measurable α)
    (hγ : Measurable γ)
    (hB : ∀ r ∈ Ioo s S, ∀ r' ∈ Ioo s S, r < r' → ‖∫ x, w r x * w r' x‖ₑ ≤ α r * γ r') :
    eLpNorm (fun x => ∫ r in s..S, w r x) 2 volume ^ 2 ≤
      2 * ∫⁻ r in Ioo s S, ∫⁻ r' in Ioo s S, (if r < r' then α r * γ r' else 0) := by
  set μ : Measure ℝ := volume.restrict (Ioo s S) with hμ
  have : IsFiniteMeasure μ := by
    rw [hμ]; exact isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hΦ : ∀ x, ∫ r in s..S, w r x = ∫ r, w r x ∂μ := fun x => by
    rw [intervalIntegral.integral_of_le hsS, integral_Ioc_eq_integral_Ioo]
  have hwr : ∀ r, Continuous (w r) := fun r => hw.comp (continuous_const.prodMk continuous_id)
  have hae : ∀ᵐ r ∂μ, r ∈ Ioo s S := ae_restrict_mem measurableSet_Ioo
  have hae2 : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ioo s S ∧ p.2 ∈ Ioo s S :=
    (Measure.quasiMeasurePreserving_fst.ae hae).and (Measure.quasiMeasurePreserving_snd.ae hae)
  have hmem : ∀ r ∈ Ioo s S, MemLp (w r) 2 volume := fun r hr => by
    unfold MemLp
    rw [inhmgELpNorm_eq_eLpNorm one_le_two]
    exact (hwM r hr).trans_lt hM.lt_top
  set F : Plane → ℝ × ℝ → ℝ := fun x p => w p.1 x * w p.2 x with hF
  have hFc : Continuous (Function.uncurry F) :=
    (hw.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).mul
      (hw.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst))
  have hbound : ∀ p : ℝ × ℝ, p.1 ∈ Ioo s S → p.2 ∈ Ioo s S →
      ∫⁻ x, ‖F x p‖ₑ ≤ M * M := by
    intro p h1 h2
    have hL : ∀ r, eLpNorm (w r) 2 volume = (∫⁻ x, ‖w r x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
      intro r
      have h := eLpNorm_nnreal_eq_lintegral (f := w r) (μ := volume) (p := 2) two_ne_zero
        (hwr r).aestronglyMeasurable
      simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using h
    have h := Ortho.cauchy_schwarz (μ := volume) (f := fun x => ‖w p.1 x‖ₑ)
      (g := fun x => ‖w p.2 x‖ₑ) (hwr p.1).eNorm.aemeasurable (hwr p.2).eNorm.aemeasurable
    rw [← hL, ← hL] at h
    simp only [hF, eNorm_mul]
    exact h.trans (mul_le_mul' (hwM _ h1) (hwM _ h2))
  have hint : Integrable (Function.uncurry F) (volume.prod (μ.prod μ)) := by
    refine ⟨hFc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hFc.eNorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => M * M) ?_) ?_
    · filter_upwards [hae2] with p hp using hbound p hp.1 hp.2
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hM.lt_top hM.lt_top) (measure_lt_top _ _)
  have hsq : ∀ x, (∫ r in s..S, w r x) ^ 2 = ∫ p, F x p ∂μ.prod μ := fun x => by
    rw [hΦ, sq]
    exact (integral_prod_mul (fun r => w r x) (fun r => w r x)).symm
  have hsqi : Integrable fun x => (∫ r in s..S, w r x) ^ 2 := by
    simp only [hsq]
    exact hint.integral_prod_left
  have hΦc : Continuous fun x => ∫ r in s..S, w r x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x r => w r x) (hw.comp continuous_swap) s S
  have h1 : eLpNorm (fun x => ∫ r in s..S, w r x) 2 volume ^ 2 =
      ENNReal.ofReal (∫ x, (∫ r in s..S, w r x) ^ 2) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := fun x => ∫ r in s..S, w r x) (μ := volume)
      (p := 2) two_ne_zero hΦc.aestronglyMeasurable
    rw [ofReal_integral_eq_lintegral_ofReal hsqi (Eventually.of_forall fun _ => sq_nonneg _)]
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at h
    rw [h]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  set G : ℝ × ℝ → ℝ≥0∞ := fun p => if p.1 < p.2 then α p.1 * γ p.2 else 0 with hG
  have hGm : Measurable G :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hα.comp measurable_fst).mul (hγ.comp measurable_snd)) measurable_const
  have h2 : ENNReal.ofReal (∫ x, (∫ r in s..S, w r x) ^ 2) ≤
      ∫⁻ p, G p + G p.swap ∂μ.prod μ := by
    simp only [hsq]
    rw [integral_integral_swap hint]
    refine (ENNReal.ofReal_le_ofReal (Real.le_norm_self _)).trans ?_
    rw [ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    have hdiag : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
      refine (Measure.ae_prod_iff_ae_ae ?_).2 (Eventually.of_forall fun r => ?_)
      · exact (measurableSet_eq_fun measurable_fst measurable_snd).compl
      · have : ∀ᵐ r' ∂μ, r' ≠ r := by
          rw [hμ]; exact ae_restrict_of_ae (Measure.ae_ne volume r)
        filter_upwards [this] with r' hr' using hr'.symm
    filter_upwards [hae2, hdiag] with p hp hne
    rcases lt_or_gt_of_ne hne with h | h
    · refine le_trans ?_ le_self_add
      simp only [hG, ite_eq_left h]
      exact hB _ hp.1 _ hp.2 h
    · refine le_trans ?_ le_add_self
      simp only [hG, Prod.fst_swap, Prod.snd_swap, ite_eq_left h, F, mul_comm (w p.1 _)]
      exact hB _ hp.2 _ hp.1 h
  rw [h1]
  refine h2.trans_eq ?_
  rw [lintegral_add_left hGm, lintegral_prod_swap, ← two_mul, lintegral_prod _ hGm.aemeasurable]

/-- **Schur's test** for the integral in heat-time of the correlations. -/
theorem sq_eLpNorm_integral_le_scaleNorm {s S : ℝ} (hs : 0 < s) (hsS : s ≤ S)
    {w : ℝ → Plane → ℝ} (hw : Continuous (Function.uncurry w)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hwM : ∀ r ∈ Ioo s S, eLpNorm (w r) 2 volume ≤ M) {α γ : ℝ → ℝ≥0∞} (hα : Measurable α)
    (hγ : Measurable γ)
    (hB : ∀ r ∈ Ioo s S, ∀ r' ∈ Ioo s S, r < r' → ‖∫ x, w r x * w r' x‖ₑ ≤ α r * γ r') :
    eLpNorm (fun x => ∫ r in s..S, w r x) 2 volume ^ 2 ≤
      4 * scaleNorm (Ioo 0 S) 2 (fun r => ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * α r) *
        scaleNorm (Ioo 0 S) 2 (fun r => ENNReal.ofReal (r ^ (3 / 2 : ℝ)) * γ r) := by
  refine (sq_eLpNorm_integral_le hsS hw hM hwM hα hγ hB).trans ?_
  set I := Ioo s S with hI
  have hI0 : I ⊆ Ioi 0 := fun r hr => hs.trans hr.1
  set a : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (3 / 2 : ℝ)) * γ r with ha
  set b : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * α r with hb
  have ham : Measurable a := (by fun_prop : Measurable fun r : ℝ =>
    ENNReal.ofReal (r ^ (3 / 2 : ℝ))).mul hγ
  have hbm : Measurable b := (by fun_prop : Measurable fun r : ℝ =>
    ENNReal.ofReal (r ^ (1 / 2 : ℝ))).mul hα
  have hschur := Ortho.schur_near (I := I) hI0 measurableSet_Ioo ham hbm
  have heq : ∫⁻ r in I, ∫⁻ r' in I, (if r < r' then α r * γ r' else 0) =
      ∫⁻ r, ∫⁻ r', Ortho.schurK r r' * a r' * b r ∂heatMeasure I ∂heatMeasure I := by
    rw [Ortho.lintegral_heatMeasure_eq]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hI0 hr
    rw [Ortho.lintegral_heatMeasure_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r' hr' => ?_
    have hr'0 : 0 < r' := hI0 hr'
    simp only [Ortho.schurK, ha, hb]
    split_ifs with h
    · have e : r⁻¹ * (r'⁻¹ * ((r / r') ^ (1 / 2 : ℝ) * r' ^ (3 / 2 : ℝ) * r ^ (1 / 2 : ℝ))) =
          1 := by
        have h1 : r' ^ (3 / 2 : ℝ) = r' * r' ^ (1 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr'0, Real.rpow_one]
        have h2 : r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) = r := by
          rw [← Real.rpow_add hr0]; norm_num
        have h3 : r' ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr'0 _).ne'
        rw [Real.div_rpow hr0.le hr'0.le, h1]
        have h4 : r⁻¹ * (r'⁻¹ * (r ^ (1 / 2 : ℝ) / r' ^ (1 / 2 : ℝ) *
              (r' * r' ^ (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ))) =
            r⁻¹ * (r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) := by
          field_simp
        rw [h4, h2, inv_mul_cancel₀ hr0.ne']
      have e' := congrArg ENNReal.ofReal e
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_one] at e'
      calc α r * γ r' = 1 * (α r * γ r') := (one_mul _).symm
        _ = _ := by rw [← e']; ring
    · simp
  have hsn : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ r, f r ^ 2 ∂heatMeasure I) ^ (1 / 2 : ℝ) ≤ scaleNorm (Ioo 0 S) 2 f := by
    intro f hf
    have h := eLpNorm_nnreal_eq_lintegral (f := f) (μ := heatMeasure (Ioo 0 S)) (p := 2)
      two_ne_zero hf.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, eNorm_eq_self, ENNReal.rpow_ofNat] at h
    rw [scaleNorm, h]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [Ortho.lintegral_heatMeasure_eq, Ortho.lintegral_heatMeasure_eq]
    exact lintegral_mono_set (Ioo_subset_Ioo hs.le le_rfl)
  rw [heq]
  refine (mul_le_mul_right (hschur.trans (mul_le_mul' (mul_le_mul_right (hsn a ham) _)
    (hsn b hbm))) _).trans_eq ?_
  ring

end Magnetic.GaugeDiff
