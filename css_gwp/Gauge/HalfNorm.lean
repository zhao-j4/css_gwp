module

public import css_gwp.Gauge.Defs
public import css_gwp.Magnetic.LinearDefs
import css_gwp.Caloric.Existence.Tools
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Section 7: the norm of `H^{1/2}(ℝ²)`

The seminorm of `H^{1/2}` is the `L²(ℝ² × ℝ²)` norm of the difference quotient
`(f x - f y) / |x - y|^{3/2}`. This gives the triangle inequality, Minkowski's inequality for
integrals in a parameter and lower semicontinuity under pointwise convergence. The interpolation
inequality between `L²` and `Ḣ¹` follows by scaling.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### The difference quotient -/

/-- The difference quotient `(f x - f y) / |x - y|^{3/2}`. -/
private noncomputable def diffQ (f : Plane → ℝ) (p : Plane × Plane) : ℝ :=
  (f p.1 - f p.2) / ‖p.1 - p.2‖ ^ (3 / 2 : ℝ)

private lemma eNorm_diffQ_sq (f : Plane → ℝ) (x y : Plane) :
    ‖diffQ f (x, y)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f x - f y‖ ^ 2 / ‖x - y‖ ^ 3) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
    Real.rpow_two]
  congr 1
  have h : (‖x - y‖ ^ (3 / 2 : ℝ)) ^ 2 = ‖x - y‖ ^ 3 := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _), ← Real.rpow_natCast ‖x - y‖ 3]
    norm_num
  rw [diffQ, norm_div, div_pow, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), h]

private lemma measurable_diffQ {f : Plane → ℝ} (hf : Measurable f) : Measurable (diffQ f) :=
  ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).div
    ((measurable_fst.sub measurable_snd).norm.pow_const _)

private lemma halfNorm_eq {f : Plane → ℝ} (hf : Measurable f) :
    halfNorm f = eLpNorm f 2 volume + eLpNorm (diffQ f) 2 (volume.prod volume) := by
  have hm := measurable_diffQ hf
  rw [halfNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable, ENNReal.toReal_ofNat,
    lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable]
  simp only [eNorm_diffQ_sq]

/-! ### Triangle inequality and lower semicontinuity -/

/-- `‖f + g‖_{H^{1/2}} ≤ 2 (‖f‖_{H^{1/2}} + ‖g‖_{H^{1/2}})`. -/
theorem halfNorm_add_le {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    halfNorm (fun x => f x + g x) ≤ 2 * (halfNorm f + halfNorm g) := by
  have h : diffQ (fun x => f x + g x) = diffQ f + diffQ g := by
    funext p
    simp only [diffQ, Pi.add_apply]
    ring
  have hfg : Measurable fun x => f x + g x := (hf.add hg).measurable
  rw [halfNorm_eq hf.measurable, halfNorm_eq hg.measurable, halfNorm_eq hfg, h, two_mul]
  refine le_trans ?_ le_self_add
  refine (add_le_add (eLpNorm_add_le (f := f) (g := g) one_le_two)
    (eLpNorm_add_le (f := diffQ f) (g := diffQ g) one_le_two)).trans_eq ?_
  ring

/-- `H^{1/2}` norms are lower semicontinuous under pointwise convergence. -/
theorem halfNorm_le_of_tendsto {f : ℕ → Plane → ℝ} {g : Plane → ℝ} (hf : ∀ n, Continuous (f n))
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {K : ℝ≥0∞} (hK : ∀ n, halfNorm (f n) ≤ K) :
    halfNorm g ≤ 2 * K := by
  have hg : Measurable g :=
    measurable_of_tendsto_metrizable (fun n => (hf n).measurable) (tendsto_pi_nhds.2 h)
  have hK' : ∀ n, eLpNorm (f n) 2 volume ≤ K ∧
      eLpNorm (diffQ (f n)) 2 (volume.prod volume) ≤ K := fun n => by
    have := hK n
    rw [halfNorm_eq (hf n).measurable] at this
    exact ⟨le_self_add.trans this, le_add_self.trans this⟩
  rw [halfNorm_eq hg, two_mul]
  refine add_le_add ?_ ?_
  · refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hf n).aestronglyMeasurable) g
      hg.aestronglyMeasurable (Eventually.of_forall h)).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hK' n).1)
  · refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => (measurable_diffQ (hf n).measurable).aestronglyMeasurable) (diffQ g)
      (measurable_diffQ hg).aestronglyMeasurable
      (Eventually.of_forall fun p : Plane × Plane =>
        ((h p.1).sub (h p.2)).div_const (‖p.1 - p.2‖ ^ (3 / 2 : ℝ)))).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hK' n).2)

/-! ### Minkowski's inequality -/

private lemma eNorm_intervalIntegral_le_lintegral {a b : ℝ} (hab : a ≤ b) (v : ℝ → ℝ) :
    ‖∫ r in a..b, v r‖ₑ ≤ ∫⁻ r in Ioo a b, ‖v r‖ₑ := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact eNorm_integral_le_lintegral_eNorm _

private lemma eLpNorm_two_parametric_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {F : α → ℝ} {G : ℝ → α → ℝ} {ν : Measure ℝ} [SFinite ν]
    (hG : Measurable (Function.uncurry G)) (hF : AEStronglyMeasurable F μ)
    (h : ∀ x, ‖F x‖ₑ ≤ ∫⁻ r, ‖G r x‖ₑ ∂ν) :
    eLpNorm F 2 μ ≤ ∫⁻ r, eLpNorm (G r) 2 μ ∂ν := by
  refine (eLpNorm_mono_eNorm (g := fun x => ∫⁻ r, ‖G r x‖ₑ ∂ν) hF fun x => ?_).trans ?_
  · simpa only [eNorm_eq_self] using h x
  refine (Existence.eLpNorm_lintegral_le (G := fun r x => ‖G r x‖ₑ) hG.eNorm.aemeasurable
    ENNReal.one_lt_two ENNReal.ofNat_ne_top).trans_eq ?_
  refine lintegral_congr fun r => eLpNorm_eNorm _ ?_
  exact (hG.comp measurable_prodMk_left).aestronglyMeasurable

/-- Minkowski's inequality for the norm of `H^{1/2}`. -/
theorem halfNorm_intervalIntegral_le {u : ℝ → Plane → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn (fun z : ℝ × Plane => u z.1 z.2) (Icc a b ×ˢ univ)) :
    halfNorm (fun x => ∫ r in a..b, u r x) ≤ 2 * ∫⁻ r in Ioo a b, halfNorm (u r) := by
  set v : ℝ → Plane → ℝ := fun r x => u (projIcc a b hab r) x with hvdef
  have hv : Continuous (Function.uncurry v) :=
    hu.comp_continuous (f := fun z : ℝ × Plane => (((projIcc a b hab z.1 : ℝ)), z.2))
      ((continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk
        continuous_snd) fun z => ⟨(projIcc a b hab z.1).2, mem_univ _⟩
  have hvu : ∀ r ∈ Icc a b, v r = u r := fun r hr => by
    funext x
    simp only [hvdef, projIcc_of_mem hab hr]
  have hsl : ∀ r, Continuous (v r) := fun r => hv.comp (continuous_const.prodMk continuous_id)
  have hI : (fun x => ∫ r in a..b, u r x) = fun x => ∫ r in a..b, v r x := by
    funext x
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hab] at hr
    exact congrFun (hvu r hr).symm x
  have hr : ∫⁻ r in Ioo a b, halfNorm (u r) = ∫⁻ r in Ioo a b, halfNorm (v r) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr => by
      rw [hvu r (Ioo_subset_Icc_self hr)]
  rw [hI, hr]
  set w : Plane → ℝ := fun x => ∫ r in a..b, v r x with hwdef
  have hw : Continuous w :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x r => v r x) (hv.comp continuous_swap) a b
  have h1 : eLpNorm w 2 volume ≤ ∫⁻ r in Ioo a b, eLpNorm (v r) 2 volume :=
    eLpNorm_two_parametric_le hv.measurable hw.aestronglyMeasurable fun x =>
      eNorm_intervalIntegral_le_lintegral hab _
  have h2 : eLpNorm (diffQ w) 2 (volume.prod volume) ≤
      ∫⁻ r in Ioo a b, eLpNorm (diffQ (v r)) 2 (volume.prod volume) := by
    refine eLpNorm_two_parametric_le (G := fun r => diffQ (v r)) ?_
      (measurable_diffQ hw.measurable).aestronglyMeasurable fun p => ?_
    · have m1 : Measurable fun z : ℝ × Plane × Plane => v z.1 z.2.1 :=
        hv.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have m2 : Measurable fun z : ℝ × Plane × Plane => v z.1 z.2.2 :=
        hv.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      exact (m1.sub m2).div (((measurable_fst.comp measurable_snd).sub
        (measurable_snd.comp measurable_snd)).norm.pow_const _)
    · have hi : ∀ x, IntervalIntegrable (fun r => v r x) volume a b := fun x =>
        (hv.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have : diffQ w p = ∫ r in a..b, diffQ (v r) p := by
        simp only [diffQ, hwdef]
        rw [← intervalIntegral.integral_sub (hi _) (hi _), intervalIntegral.integral_div]
      rw [this]
      exact eNorm_intervalIntegral_le_lintegral hab _
  rw [halfNorm_eq hw.measurable, two_mul]
  refine le_trans ?_ le_self_add
  refine (add_le_add h1 h2).trans ((le_lintegral_add _ _).trans_eq ?_)
  exact lintegral_congr fun r => (halfNorm_eq (hsl r).measurable).symm

/-! ### Interpolation -/

/-- `∫_{ℝ²} min (4, |h|²) / |h|³ dh < ∞`. -/
private lemma integrable_min_div_cube :
    Integrable fun h : Plane => min 4 (‖h‖ ^ 2) / ‖h‖ ^ 3 := by
  refine (integrable_fun_norm_addHaar (volume : Measure Plane)
    (f := fun r : ℝ => min 4 (r ^ 2) / r ^ 3)).2 ?_
  have hd : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  simp only [hd, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  have hm : Measurable fun r : ℝ => r * (min 4 (r ^ 2) / r ^ 3) := by fun_prop
  have hval : ∀ r : ℝ, 0 < r → r * (min 4 (r ^ 2) / r ^ 3) = min 4 (r ^ 2) / r ^ 2 := by
    intro r hr
    field_simp
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne)
      hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
    have h0 : (0 : ℝ) ≤ min 4 (r ^ 2) := le_min (by norm_num) (sq_nonneg _)
    rw [hval r hr.1, Real.norm_of_nonneg (div_nonneg h0 (sq_nonneg _))]
    exact div_le_one_of_le₀ (min_le_right _ _) (sq_nonneg _)
  · have hi : IntegrableOn (fun r : ℝ => 4 * r ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul 4
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := one_pos.trans hr
    have h0 : (0 : ℝ) ≤ min 4 (r ^ 2) := le_min (by norm_num) (sq_nonneg _)
    rw [hval r hr0, Real.norm_of_nonneg (div_nonneg h0 (sq_nonneg _)),
      Real.rpow_neg hr0.le, Real.rpow_two, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)

/-- `‖f(· + h) - f‖_{L²} ≤ |h| ∑_j ‖∂_j f‖_{L²}`. -/
private lemma eLpNorm_translate_sub_le {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (h : Plane) :
    eLpNorm (fun x => f (x + h) - f x) 2 volume ≤
      ‖h‖ₑ * ∑ j, eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume := by
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  set g : Fin 2 → Plane → ℝ := fun j x => fderiv ℝ f x (e j) with hgdef
  have hg : ∀ j, Continuous (g j) := fun j => hD.clm_apply continuous_const
  set G : ℝ → Plane → ℝ := fun t x => ‖h‖ * ∑ j, ‖g j (x + t • h)‖ with hGdef
  have hG : Continuous (Function.uncurry G) := by
    refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
    exact ((hg j).comp (continuous_snd.add (continuous_fst.smul continuous_const))).norm
  have hsum : ∀ z : Plane, ‖fderiv ℝ f z h‖ ≤ ‖h‖ * ∑ j, ‖g j z‖ := by
    intro z
    have hh : h = ∑ j, h j • e j := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_two, e]
    have hz : fderiv ℝ f z h = ∑ j, h j * g j z := by
      conv_lhs => rw [hh]
      simp only [map_sum, map_smul, smul_eq_mul, hgdef]
    rw [hz, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le h j) (norm_nonneg _)
  have hpt : ∀ x, ‖f (x + h) - f x‖ₑ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖G t x‖ₑ := by
    intro x
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • h)) (fderiv ℝ f (x + t • h) h) t := by
      intro t
      have hl : HasDerivAt (fun t : ℝ => x + t • h) h t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_add x
      exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hl
    have hc : Continuous fun t : ℝ => fderiv ℝ f (x + t • h) h :=
      (hD.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have he : f (x + h) - f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • h) h := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hc.intervalIntegrable _ _)]
      simp
    rw [he]
    refine (eNorm_intervalIntegral_le_lintegral zero_le_one _).trans (lintegral_mono fun t => ?_)
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hsum _).trans (le_abs_self _))
  refine (eLpNorm_two_parametric_le hG.measurable
    ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      hf.continuous).aestronglyMeasurable hpt).trans ?_
  have hslice : ∀ t : ℝ, eLpNorm (G t) 2 volume ≤
      ‖h‖ₑ * ∑ j, eLpNorm (g j) 2 volume := by
    intro t
    have hm : ∀ j, AEStronglyMeasurable (fun x => ‖g j (x + t • h)‖) volume := fun j =>
      ((hg j).comp (continuous_id.add continuous_const)).norm.aestronglyMeasurable
    have e1 : G t = ‖h‖ • ∑ j, fun x => ‖g j (x + t • h)‖ := by
      funext x
      simp only [hGdef, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [e1, eLpNorm_const_smul, eNorm_norm]
    refine mul_le_mul_right ((eLpNorm_sum_le one_le_two).trans
      (Finset.sum_le_sum fun j _ => ?_)) _
    rw [eLpNorm_norm _ (show AEStronglyMeasurable (fun x => g j (x + t • h)) volume from
      ((hg j).comp (continuous_id.add continuous_const)).aestronglyMeasurable)]
    exact (eLpNorm_comp_measurePreserving (hg j).aestronglyMeasurable
      (measurePreserving_add_right volume (t • h))).le
  refine (lintegral_mono hslice).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- The seminorm of `H^{1/2}` written with translations. -/
private lemma eLpNorm_diffQ_sq {f : Plane → ℝ} (hf : Continuous f) :
    eLpNorm (diffQ f) 2 (volume.prod volume) ^ (2 : ℝ) =
      ∫⁻ h : Plane, eLpNorm (fun x => f (x + h) - f x) 2 volume ^ (2 : ℝ) *
        ENNReal.ofReal (‖h‖ ^ 3)⁻¹ := by
  have sq : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (u : α → ℝ),
      AEStronglyMeasurable u μ → eLpNorm u 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
    intro α _ μ u hu
    have := eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := μ) (p := 2) two_ne_zero hu
    simpa using this
  have hm := measurable_diffQ hf.measurable
  set F : Plane → Plane → ℝ≥0∞ := fun x h =>
    ‖f (x + h) - f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖h‖ ^ 3)⁻¹ with hF
  have hFm : Measurable (Function.uncurry F) := by
    refine Measurable.mul ?_ ?_
    · exact ((hf.comp (continuous_fst.add continuous_snd)).sub
        (hf.comp continuous_fst)).measurable.eNorm.pow_const _
    · exact ((measurable_snd.norm.pow_const 3).inv).ennreal_ofReal
  have h1 : ∀ x, ∫⁻ y, ‖diffQ f (x, y)‖ₑ ^ (2 : ℝ) = ∫⁻ h, F x h := by
    intro x
    rw [← lintegral_add_left_eq_self (fun y => ‖diffQ f (x, y)‖ₑ ^ (2 : ℝ)) x]
    refine lintegral_congr fun h => ?_
    rw [eNorm_diffQ_sq, sub_add_cancel_left, norm_neg, div_eq_mul_inv,
      ENNReal.ofReal_mul (sq_nonneg _), norm_sub_rev, hF]
    simp only
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two]
  rw [sq _ _ hm.aestronglyMeasurable,
    lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable, lintegral_congr h1,
    lintegral_lintegral_swap hFm.aemeasurable]
  refine lintegral_congr fun h => ?_
  have hc : AEStronglyMeasurable (fun x => f (x + h) - f x) volume :=
    ((hf.comp (continuous_id.add continuous_const)).sub hf).aestronglyMeasurable
  rw [sq _ _ hc, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

/-- The scaled form of the interpolation inequality: the seminorm of `H^{1/2}` is at most a
constant times `(a b)^{1/2}` if `‖f(· + h) - f‖₂ ≤ min (2a, |h| b)`. -/
private lemma seminorm_le_of_translate : ∃ K : ℝ≥0, ∀ (f : Plane → ℝ), Continuous f →
    ∀ a b : ℝ, 0 < a → 0 < b →
    (∀ h : Plane, eLpNorm (fun x => f (x + h) - f x) 2 volume ≤ ENNReal.ofReal (2 * a)) →
    (∀ h : Plane, eLpNorm (fun x => f (x + h) - f x) 2 volume ≤ ENNReal.ofReal (‖h‖ * b)) →
    eLpNorm (diffQ f) 2 (volume.prod volume) ^ (2 : ℝ) ≤ K * ENNReal.ofReal (a * b) := by
  set w : Plane → ℝ := fun h => min 4 (‖h‖ ^ 2) / ‖h‖ ^ 3 with hw
  have hw0 : ∀ h, 0 ≤ w h := fun h =>
    div_nonneg (le_min (by norm_num) (sq_nonneg _)) (pow_nonneg (norm_nonneg _) _)
  refine ⟨(∫ h, w h).toNNReal, fun f hf a b ha hb h1 h2 => ?_⟩
  set R := a / b with hR
  have hR0 : 0 < R := div_pos ha hb
  have hpt : ∀ h : Plane, eLpNorm (fun x => f (x + h) - f x) 2 volume ^ (2 : ℝ) *
      ENNReal.ofReal (‖h‖ ^ 3)⁻¹ ≤ ENNReal.ofReal (b ^ 3 / a) * ENNReal.ofReal (w (R⁻¹ • h)) := by
    intro h
    have hmin : eLpNorm (fun x => f (x + h) - f x) 2 volume ≤
        ENNReal.ofReal (min (2 * a) (‖h‖ * b)) := by
      rcases le_total (2 * a) (‖h‖ * b) with hc | hc
      · rw [min_eq_left hc]; exact h1 h
      · rw [min_eq_right hc]; exact h2 h
    have h0 : 0 ≤ min (2 * a) (‖h‖ * b) :=
      le_min (by positivity) (mul_nonneg (norm_nonneg _) hb.le)
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow hmin zero_le_two) _).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg h0 zero_le_two, Real.rpow_two,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hn : ‖R⁻¹ • h‖ = ‖h‖ * b / a := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, hR]
      field_simp
    have hsq : min (2 * a) (‖h‖ * b) ^ 2 = a ^ 2 * min 4 ((‖h‖ * b / a) ^ 2) := by
      have e1 : ‖h‖ * b = a * (‖h‖ * b / a) := by field_simp
      have e2 : ∀ t : ℝ, 0 ≤ t → min (2 * a) (a * t) ^ 2 = a ^ 2 * min 4 (t ^ 2) := by
        intro t ht
        rcases le_total t 2 with h | h
        · rw [min_eq_right (by nlinarith only [h, ha]), min_eq_right (by nlinarith only [h, ht])]
          ring
        · rw [min_eq_left (by nlinarith only [h, ha]), min_eq_left (by nlinarith only [h])]
          ring
      conv_lhs => rw [e1]
      exact e2 _ (div_nonneg (mul_nonneg (norm_nonneg _) hb.le) ha.le)
    rcases eq_or_ne h 0 with rfl | hh
    · simp [hw]
    have hh' : ‖h‖ ≠ 0 := norm_ne_zero_iff.2 hh
    rw [hw]
    simp only
    rw [hn, hsq]
    field_simp
  rw [eLpNorm_diffQ_sq hf]
  refine (lintegral_mono hpt).trans_eq ?_
  have hint : Integrable fun h : Plane => w (R⁻¹ • h) :=
    integrable_min_div_cube.comp_smul (inv_ne_zero hR0.ne')
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun h => hw0 _),
    Measure.integral_comp_inv_smul_of_nonneg volume w hR0.le]
  have hd : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rw [hd, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  change _ = ENNReal.ofReal (∫ h, w h) * _
  rw [← ENNReal.ofReal_mul (integral_nonneg hw0)]
  congr 1
  rw [hR]
  field_simp

/-- `‖f‖_{H^{1/2}} ≲ ‖f‖_{L²} + ‖f‖_{L²}^{1/2} ‖∇f‖_{L²}^{1/2}`. -/
theorem halfNorm_le_interpolation : ∃ K : ℝ≥0, ∀ f : Plane → ℝ, ContDiff ℝ 1 f →
    halfNorm f ≤ K * (eLpNorm f 2 volume +
      eLpNorm f 2 volume ^ (1 / 2 : ℝ) *
        (∑ j, eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume) ^ (1 / 2 : ℝ)) := by
  obtain ⟨K, hK⟩ := seminorm_le_of_translate
  refine ⟨1 + NNReal.sqrt K, fun f hf => ?_⟩
  set A := eLpNorm f 2 volume with hAdef
  set B := ∑ j, eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume with hBdef
  have hc := hf.continuous
  have hK1 : (1 : ℝ≥0∞) ≤ (1 + NNReal.sqrt K : ℝ≥0) := by exact_mod_cast le_self_add
  have hfin : A ≠ ⊤ → eLpNorm (diffQ f) 2 (volume.prod volume) ≤
      (1 + NNReal.sqrt K : ℝ≥0) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    intro hA
    have htr : ∀ h : Plane, eLpNorm (fun x => f (x + h) - f x) 2 volume ≤ 2 * A := by
      intro h
      have hs : AEStronglyMeasurable (fun x => f (x + h)) volume :=
        (hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      refine (eLpNorm_sub_le (f := fun x => f (x + h)) (g := f) one_le_two).trans_eq ?_
      have e1 : eLpNorm (fun x => f (x + h)) 2 volume = A :=
        eLpNorm_comp_measurePreserving hc.aestronglyMeasurable
          (measurePreserving_add_right volume h)
      rw [e1, two_mul]
    have htr' := eLpNorm_translate_sub_le hf
    have hz : (∀ h : Plane, eLpNorm (fun x => f (x + h) - f x) 2 volume = 0) →
        eLpNorm (diffQ f) 2 (volume.prod volume) = 0 := by
      intro h0
      have := eLpNorm_diffQ_sq hc
      simp only [h0, ENNReal.zero_rpow_of_pos two_pos, zero_mul, lintegral_zero] at this
      exact (ENNReal.rpow_eq_zero_iff_of_pos two_pos).1 this
    rcases eq_or_ne A 0 with hA0 | hA0
    · rw [hz fun h => le_antisymm ((htr h).trans_eq (by rw [hA0, mul_zero])) zero_le]
      exact zero_le
    rcases eq_or_ne B 0 with hB0 | hB0
    · rw [hz fun h => le_antisymm ((htr' h).trans_eq (by rw [← hBdef, hB0, mul_zero])) zero_le]
      exact zero_le
    rcases eq_or_ne B ⊤ with hBt | hBt
    · rw [hBt, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by simp [hA0, hA]),
        ENNReal.mul_top (ne_of_gt (zero_lt_one.trans_le hK1))]
      exact le_top
    have ha : 0 < A.toReal := ENNReal.toReal_pos hA0 hA
    have hb : 0 < B.toReal := ENNReal.toReal_pos hB0 hBt
    have h := hK f hc A.toReal B.toReal ha hb (fun h => by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hA, ENNReal.ofReal_ofNat]
        exact htr h) (fun h => by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal hBt, ofReal_norm]
        exact htr' h)
    rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hBt] at h
    have h' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h'
    norm_num only [ENNReal.rpow_one] at h'
    refine h'.trans (mul_le_mul_left ?_ _)
    rw [NNReal.sqrt_eq_rpow, ENNReal.coe_add, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    exact le_add_self
  rw [halfNorm_eq hc.measurable]
  rcases eq_or_ne A ⊤ with hA | hA
  · rw [← hAdef, hA, top_add, top_add,
      ENNReal.mul_top (ne_of_gt (zero_lt_one.trans_le hK1))]
  rw [← hAdef, mul_add]
  refine add_le_add (le_mul_of_one_le_left zero_le hK1) ((hfin hA).trans ?_)
  exact le_rfl

end Magnetic
