module

public import css_gwp.Conclusion.Distributional.HeatDivPot.Basic
public import css_gwp.Magnetic.Heat.Initial
import css_gwp.Caloric.Existence.Tools

/-!
# Kernel estimates for the heat equation of the gauge function

Pointwise bounds and the semigroup law for `∂_j e^{σΔ}` on `L² + L^{6/5}`, Fubini's theorem for
time integrals of bounded continuous functions, and the triangle inequality for `‖∇²·‖₂`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.GaugeEquation

open Magnetic.Heat

/-! ### The kernels `∂_j e^{σΔ}` on `L² + L^{6/5}` -/

/-- `|∂_j e^{σΔ} u| ≤ C(σ) ‖u‖_{L² + L^{6/5}}`. -/
theorem eNorm_dheat_le_normSum {σ : ℝ} (hσ : 0 < σ) : ∃ C : ℝ≥0,
    ∀ (u : Plane → ℝ) (j : Fin 2) (x : Plane), normSum 2 (6 / 5) u < ⊤ →
      ‖dheat j σ u x‖ₑ ≤ C * normSum 2 (6 / 5) u := by
  set a : ℝ := 2 * σ ^ (-(1 / 2) - ((2 : ℝ≥0∞)⁻¹).toReal) with ha
  set b : ℝ := 2 * σ ^ (-(1 / 2) - (((6 : ℝ≥0∞) / 5)⁻¹).toReal) with hb
  have ha0 : 0 < a := by positivity
  refine ⟨(max a b).toNNReal, fun u j x hu => ?_⟩
  refine le_mul_normSum (ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2
    (lt_max_of_lt_left ha0)).ne') ENNReal.coe_ne_top fun g hg hh => ?_
  have ag := heatAdm_of_memLp one_le_two hg
  have ah := heatAdm_of_memLp one_le_six_div_five hh
  have esum : dheat j σ u x = dheat j σ g x + dheat j σ (fun y => u y - g y) x := by
    simp only [dheat]
    rw [← integral_add (integrable_dHeatKernel_smul ag j hσ x)
      (integrable_dHeatKernel_smul ah j hσ x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    ring
  have key : ∀ (v : Plane → ℝ) (q : ℝ≥0∞), 1 ≤ q → MemLp v q volume →
      ‖dheat j σ v x‖ₑ ≤
        ENNReal.ofReal (2 * σ ^ (-(1 / 2) - (q⁻¹).toReal)) * eLpNorm v q volume := by
    intro v q hq hv
    rw [← fderiv_heat_apply (heatAdm_of_memLp hq hv) hσ x j]
    exact enorm_fderiv_heat_le_eLpNorm hσ hq hv j x
  rw [esum, mul_add]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (key g 2 one_le_two hg).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left a b)) _)
  · exact (key _ _ one_le_six_div_five hh).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right a b)) _)

/-- `∂_j e^{σΔ} u - ∂_j e^{σΔ} v = ∂_j e^{σΔ} (u - v)`. -/
theorem dheat_sub_of_normSum {u v : Plane → ℝ} (hu : normSum 2 (6 / 5) u < ⊤)
    (hv : normSum 2 (6 / 5) v < ⊤) {σ : ℝ} (hσ : 0 < σ) (j : Fin 2) (x : Plane) :
    dheat j σ u x - dheat j σ v x = dheat j σ (fun y => u y - v y) x := by
  simp only [dheat]
  rw [← integral_sub
    (integrable_dHeatKernel_smul (heatAdm_of_normSum_lt_top hu) j hσ x)
    (integrable_dHeatKernel_smul (heatAdm_of_normSum_lt_top hv) j hσ x)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  ring

/-- The semigroup law `e^{σΔ} ∂_j e^{σΔ} = ∂_j e^{2σΔ}` on `L^q`. -/
theorem heat_dheat_memLp {v : Plane → ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (hq2 : q ≤ 2)
    (hv : MemLp v q volume) {σ : ℝ} (hσ : 0 < σ) (j : Fin 2) :
    HeatAdm (dheat j σ v) ∧ heat σ (dheat j σ v) = dheat j (σ + σ) v := by
  have e1 : ∀ τ : ℝ, 0 < τ → iterD e [j] (heat τ v) = dheat j τ v := fun τ hτ =>
    funext fun x => fderiv_heat_apply (heatAdm_of_memLp hq hv) hτ x j
  refine ⟨?_, ?_⟩
  · rw [← e1 σ hσ]
    exact heatAdm_of_memLp one_le_two (memLp_iterD_heat [j] hq hq2 hv hσ)
  · rw [← e1 σ hσ, ← e1 (σ + σ) (add_pos hσ hσ), iterD_heat_add [j] hq hv hσ hσ]

/-- The semigroup law `e^{σΔ} ∂_j e^{σΔ} = ∂_j e^{2σΔ}` on `L² + L^{6/5}`. -/
theorem heat_dheat_normSum {u : Plane → ℝ} (hu : normSum 2 (6 / 5) u < ⊤) {σ : ℝ}
    (hσ : 0 < σ) (j : Fin 2) (x : Plane) :
    heat σ (dheat j σ u) x = dheat j (σ + σ) u x := by
  obtain ⟨g, hg, hh⟩ := exists_split_of_normSum_lt_top hu
  have h2 : (6 / 5 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨a1, a2⟩ := heat_dheat_memLp one_le_two le_rfl hg hσ j
  obtain ⟨b1, b2⟩ := heat_dheat_memLp one_le_six_div_five h2 hh hσ j
  have esum : ∀ τ : ℝ, 0 < τ →
      dheat j τ u = dheat j τ g + dheat j τ (fun y => u y - g y) := by
    intro τ hτ
    funext y
    simp only [dheat, Pi.add_apply]
    rw [← integral_add (integrable_dHeatKernel_smul (heatAdm_of_memLp one_le_two hg) j hτ y)
      (integrable_dHeatKernel_smul (heatAdm_of_memLp one_le_six_div_five hh) j hτ y)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul]
    ring
  rw [esum σ hσ, esum (σ + σ) (add_pos hσ hσ), heat_add a1 b1 hσ x, a2, b2, Pi.add_apply]

/-! ### Time integrals of bounded continuous functions -/

/-- `r ↦ ∫ G(r, y) w(y) dy` is continuous for bounded continuous `G` and integrable `w`. -/
theorem continuous_integral_mul_of_bdd {G : ℝ → Plane → ℝ}
    (hG : Continuous (Function.uncurry G)) {M : ℝ} (hM : ∀ r y, ‖G r y‖ ≤ M) {w : Plane → ℝ}
    (hw : Integrable w) : Continuous fun r => ∫ y, G r y * w y := by
  refine continuous_of_dominated (bound := fun y => M * ‖w y‖) (fun r => ?_) (fun r => ?_)
    (hw.norm.const_mul M) (Eventually.of_forall fun y => ?_)
  · exact (hG.comp (Continuous.prodMk_right r)).aestronglyMeasurable.mul
      hw.aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM r y) (norm_nonneg _)
  · exact (hG.comp (Continuous.prodMk_left y)).mul continuous_const

/-- Fubini's theorem for `∫_a^b G(r, ·) dr` paired with an integrable function. -/
theorem integral_intervalIntegral_mul {G : ℝ → Plane → ℝ}
    (hG : Continuous (Function.uncurry G)) {M : ℝ} (hM : ∀ r y, ‖G r y‖ ≤ M) {w : Plane → ℝ}
    (hw : Integrable w) (a b : ℝ) :
    ∫ y, (∫ r in a..b, G r y) * w y = ∫ r in a..b, ∫ y, G r y * w y := by
  have hi : Integrable (Function.uncurry fun r y => G r y * w y)
      ((volume.restrict (uIoc a b)).prod volume) := by
    have hc : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
      ⟨by simp [uIoc, Real.volume_Ioc]⟩
    refine (((integrable_const M).mul_prod hw.norm)).mono'
      (hG.aestronglyMeasurable.mul hw.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _ _) (norm_nonneg _)
  rw [intervalIntegral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall fun y =>
    (intervalIntegral.integral_mul_const _ _).symm)

/-! ### Second derivatives -/

/-- `∂_a∂_b` commutes with subtraction of smooth functions. -/
theorem iterD_two_sub {u v : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (a b : Fin 2) :
    iterD e [a, b] (fun x => u x - v x) = fun x => iterD e [a, b] u x - iterD e [a, b] v x := by
  have h1 : ∀ w : Plane → ℝ, ContDiff ℝ ∞ w →
      Differentiable ℝ fun y => fderiv ℝ w y (e b) := fun w hw =>
    ((hw.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).clm_apply
      contDiff_const).differentiable one_ne_zero
  have e1 : (fun y => fderiv ℝ (fun x => u x - v x) y (e b)) =
      fun y => fderiv ℝ u y (e b) - fderiv ℝ v y (e b) := by
    funext y
    rw [fderiv_fun_sub (hu.differentiable (by simp) y) (hv.differentiable (by simp) y),
      _root_.sub_apply]
  funext x
  change fderiv ℝ (fun y => fderiv ℝ (fun x => u x - v x) y (e b)) x (e a) = _
  rw [e1, fderiv_fun_sub (h1 u hu x) (h1 v hv x), _root_.sub_apply]
  rfl

/-- The triangle inequality for `‖∇²·‖₂` on smooth functions. -/
theorem gradNorm_two_sub_le {u v : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) :
    gradNorm 2 2 (fun x => u x - v x) ≤ gradNorm 2 2 u + gradNorm 2 2 v := by
  unfold gradNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  have e1 : List.ofFn J = [J 0, J 1] := by simp [List.ofFn_succ]
  rw [e1, iterD_two_sub hu hv]
  exact eLpNorm_sub_le one_le_two

/-- `‖∇² e^{τΔ} v‖₂ ≤ C τ^{-1} ‖v‖₂`. -/
theorem gradNorm_two_heat_le : ∃ C : ℝ≥0, ∀ (v : Plane → ℝ), MemLp v 2 volume →
    ∀ τ : ℝ, 0 < τ →
      gradNorm 2 2 (heat τ v) ≤ C * ENNReal.ofReal (τ⁻¹) * eLpNorm v 2 volume := by
  obtain ⟨C, hC⟩ := eLpNorm_iterD_heat_le (F := ℝ) 2
  refine ⟨4 * C, fun v hv τ hτ => ?_⟩
  unfold gradNorm
  refine (Finset.sum_le_card_nsmul _ _ (C * ENNReal.ofReal (τ⁻¹) * eLpNorm v 2 volume)
    fun J _ => ?_).trans_eq ?_
  · refine (hC (List.ofFn J) (by simp) 2 2 v τ one_le_two le_rfl hv hτ).trans_eq ?_
    rw [sub_self, neg_zero, zero_sub,
      show -(((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  · rw [Finset.card_univ, show Fintype.card (Fin 2 → Fin 2) = 4 by simp, nsmul_eq_mul]
    push_cast
    ring

/-- `e^{σΔ}(∑_j ∂_j e^{σΔ}f_j) = ∑_j ∂_j e^{2σΔ}f_j` for `f_j ∈ L² + L^{6/5}`. -/
theorem heat_divHeat {f : Fin 2 → Plane → ℝ} (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {σ : ℝ}
    (hσ : 0 < σ) (x : Plane) : heat σ (divHeat f σ) x = divHeat f (σ + σ) x := by
  have h65 : (6 / 5 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  have h5 : ∀ j, HeatAdm (dheat j σ (f j)) := by
    intro j
    obtain ⟨g, hg, hh⟩ := exists_split_of_normSum_lt_top (hf j)
    have a1 := (heat_dheat_memLp one_le_two le_rfl hg hσ j).1
    have a2 := (heat_dheat_memLp one_le_six_div_five h65 hh hσ j).1
    have e1 : dheat j σ (f j) = dheat j σ g + dheat j σ (fun y => f j y - g y) := by
      funext y
      have hg' : normSum 2 (6 / 5) g < ⊤ :=
        (iInf_le _ g).trans_lt (by simpa using hg.eLpNorm_lt_top)
      have e2 := dheat_sub_of_normSum (hf j) hg' hσ j y
      rw [Pi.add_apply, ← e2]
      ring
    rw [e1]
    exact a1.add a2
  have h4 : divHeat f σ = dheat 0 σ (f 0) + dheat 1 σ (f 1) := by
    funext y
    simp only [divHeat, Fin.sum_univ_two, Pi.add_apply]
  rw [h4, heat_add (h5 0) (h5 1) hσ x, heat_dheat_normSum (hf 0) hσ 0 x,
    heat_dheat_normSum (hf 1) hσ 1 x]
  simp only [divHeat, Fin.sum_univ_two]

/-- `‖∫_s^t w(r, ·) dr‖₂ ≤ B |t - s|` if `‖w(r, ·)‖₂ ≤ B`. -/
theorem eLpNorm_intervalIntegral_sub_le {w : ℝ → Plane → ℝ}
    (hw : Continuous (Function.uncurry w)) {B : ℝ≥0∞} (hB : ∀ r, eLpNorm (w r) 2 volume ≤ B)
    (s t : ℝ) :
    eLpNorm (fun x => (∫ r in (0 : ℝ)..t, w r x) - ∫ r in (0 : ℝ)..s, w r x) 2 volume ≤
      B * ENNReal.ofReal |t - s| := by
  have hii : ∀ x a b, IntervalIntegrable (fun r => w r x) volume a b := fun x a b =>
    (hw.comp (Continuous.prodMk_left x)).intervalIntegrable a b
  have e1 : (fun x => (∫ r in (0 : ℝ)..t, w r x) - ∫ r in (0 : ℝ)..s, w r x) =
      fun x => ∫ r in s..t, w r x := by
    funext x
    exact intervalIntegral.integral_interval_sub_left (hii x 0 t) (hii x 0 s)
  have hsw : Continuous (Function.uncurry fun (x : Plane) r => w r x) := hw.comp continuous_swap
  have hm : AEStronglyMeasurable (fun x => ∫ r in s..t, w r x) volume :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hsw s
      t).aestronglyMeasurable
  rw [e1]
  have h1 : eLpNorm (fun x => ∫ r in s..t, w r x) 2 volume ≤
      eLpNorm (fun x => ∫⁻ r in uIoc s t, ‖w r x‖ₑ) 2 volume := by
    refine eLpNorm_mono_eNorm hm fun x => ?_
    rw [eNorm_eq_self, ← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc,
      ofReal_norm]
    exact eNorm_integral_le_lintegral_eNorm _
  have h2 : AEMeasurable (Function.uncurry fun r x => ‖w r x‖ₑ)
      ((volume.restrict (uIoc s t)).prod volume) := hw.aestronglyMeasurable.eNorm
  refine h1.trans ((Existence.eLpNorm_lintegral_le (G := fun r x => ‖w r x‖ₑ)
    (ν := volume.restrict (uIoc s t)) h2 ENNReal.one_lt_two ENNReal.ofNat_ne_top).trans ?_)
  refine (lintegral_mono (g := fun _ => B) fun r => ?_).trans_eq ?_
  · have hr : Continuous (w r) := hw.comp (Continuous.prodMk_right r)
    rw [eLpNorm_eNorm _ hr.aestronglyMeasurable]
    exact hB r
  · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_uIoc]

end Magnetic.GaugeEquation
