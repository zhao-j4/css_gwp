module

public import css_gwp.Magnetic.Heat.Smoothing
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Space-time estimates for `e^{sΔ}` on `L²`

The tools for the parabolic Strichartz estimates of `css_gwp/Magnetic/HeatPropagator.lean`.

* `lintegral_dissipation_le`: `∫₀^∞ Σ_j ‖∂_j e^{(s/2)Δ} u‖₂² ds ≤ 2 ‖u‖₂²`. By self-adjointness the
  integrand is `-⟨u, ∂_s e^{sΔ} u⟩`, so the integral over `(a, b)` is `⟨u, e^{aΔ} u - e^{bΔ} u⟩`.
* `eLpNorm_heat_le_lintegral`: `‖e^{sΔ} u‖_p ≤ ∫_s^∞ ‖Δ e^{tΔ} u‖_p dt` for `p > 1`.
* `lintegral_hardy_le`: Hardy's inequality in `L²(ds/s)`.
* `aemeasurable_eLpNorm_iterD_heat`: `s ↦ ‖∂_J e^{sΔ} u‖_p` is measurable (it is lower
  semicontinuous).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace Magnetic.Heat

/-! ### Minkowski's integral inequality and Hardy's inequality -/

/-- **Minkowski's integral inequality** for a function already known to be in `L^p`. -/
theorem eLpNorm_le_lintegral_eLpNorm {α E G : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedAddCommGroup G] {μ : Measure α} [SFinite μ] {ν : Measure ℝ} [SFinite ν] {f : α → E}
    {W : ℝ → α → G} {p : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ⊤) (hf : MemLp f p μ)
    (hW : AEMeasurable (fun q : ℝ × α => ‖W q.1 q.2‖ₑ) (ν.prod μ))
    (hWt : ∀ᵐ t ∂ν, AEStronglyMeasurable (W t) μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ∫⁻ t, ‖W t x‖ₑ ∂ν) :
    eLpNorm f p μ ≤ ∫⁻ t, eLpNorm (W t) p μ ∂ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  set r := p.toReal with hr
  have hr1 : 1 < r := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp1
  have hr0 : 0 < r := one_pos.trans hr1
  have hr1' : 0 < r - 1 := sub_pos.2 hr1
  set N := eLpNorm f p μ with hN
  have hfm := hf.aestronglyMeasurable
  have hNt : N ≠ ⊤ := hf.eLpNorm_ne_top
  have hNr : N ^ r = ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
    rw [hN, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hfm, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  by_cases hN0 : N = 0
  · rw [hN0]; exact zero_le
  have hc : r.HolderConjugate r.conjExponent := Real.HolderConjugate.conjExponent hr1
  have hH : ∀ᵐ t ∂ν, ∫⁻ x, ‖f x‖ₑ ^ (r - 1) * ‖W t x‖ₑ ∂μ ≤ N ^ (r - 1) * eLpNorm (W t) p μ := by
    filter_upwards [hWt] with t ht
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc.symm (hfm.eNorm.pow_const _)
      ht.eNorm).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt ht]
    congr 1
    simp_rw [← ENNReal.rpow_mul]
    have h1 : (r - 1) * r.conjExponent = r := by
      rw [Real.conjExponent]; field_simp
    rw [h1, ← hNr, ← ENNReal.rpow_mul]
    congr 1
    rw [Real.conjExponent]; field_simp
  have key : N ^ (r - 1) * N ≤ N ^ (r - 1) * ∫⁻ t, eLpNorm (W t) p μ ∂ν := by
    have hpow : N ^ (r - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr1'.le hNt
    calc N ^ (r - 1) * N = N ^ r := by
          conv_rhs => rw [show r = (r - 1) + 1 by ring,
            ENNReal.rpow_add_of_nonneg _ _ hr1'.le zero_le_one, ENNReal.rpow_one]
      _ = ∫⁻ x, ‖f x‖ₑ ^ (r - 1) * ‖f x‖ₑ ∂μ := by
          rw [hNr]
          refine lintegral_congr fun x => ?_
          conv_lhs => rw [show r = (r - 1) + 1 by ring,
            ENNReal.rpow_add_of_nonneg _ _ hr1'.le zero_le_one, ENNReal.rpow_one]
      _ ≤ ∫⁻ x, ∫⁻ t, ‖f x‖ₑ ^ (r - 1) * ‖W t x‖ₑ ∂ν ∂μ := by
          refine lintegral_mono_ae (h.mono fun x hx => ?_)
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr1'.le eNorm_ne_top)]
          exact mul_le_mul_right hx _
      _ = ∫⁻ t, ∫⁻ x, ‖f x‖ₑ ^ (r - 1) * ‖W t x‖ₑ ∂μ ∂ν := by
          refine (lintegral_lintegral_swap ?_).symm
          exact ((hfm.eNorm.pow_const _).comp_snd).mul hW
      _ ≤ ∫⁻ t, N ^ (r - 1) * eLpNorm (W t) p μ ∂ν := lintegral_mono_ae hH
      _ = _ := lintegral_const_mul' _ _ hpow
  exact (ENNReal.mul_le_mul_iff_right (by simp [ENNReal.rpow_eq_zero_iff, hN0, hNt])
    (ENNReal.rpow_ne_top_of_nonneg hr1'.le hNt)).1 key

private lemma lintegral_Ioi_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫⁻ t in Ioi s, ENNReal.ofReal (t ^ (-a - 1)) = ENNReal.ofReal (a⁻¹ * s ^ (-a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) hs)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
      Real.rpow_nonneg (hs.trans ht).le _)), integral_Ioi_rpow_of_lt (by linarith) hs]
  congr 1
  rw [show -a - 1 + 1 = -a by ring]
  field_simp

private lemma lintegral_Ioc_rpow {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∫⁻ s in Ioc 0 t, ENNReal.ofReal (s ^ (a - 1)) = ENNReal.ofReal (a⁻¹ * t ^ a) := by
  have h1 : IntegrableOn (fun s : ℝ => s ^ (a - 1)) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  rw [← ofReal_integral_eq_lintegral_ofReal h1
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs =>
      Real.rpow_nonneg hs.1.le _)), ← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl (by linarith))]
  congr 1
  rw [sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
  field_simp

private lemma sq_lintegral_Ioi_le {a s : ℝ} (ha : 0 < a) (hs : 0 < s) {G : ℝ → ℝ≥0∞}
    (hG : AEMeasurable G (volume.restrict (Ioi 0))) :
    (∫⁻ t in Ioi s, G t) ^ 2 ≤ ENNReal.ofReal (a⁻¹ * s ^ (-a)) *
      ∫⁻ t in Ioi s, ENNReal.ofReal (t ^ (a + 1)) * G t ^ 2 := by
  have hG' : AEMeasurable G (volume.restrict (Ioi s)) :=
    hG.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hs.le) le_rfl)
  have h1 : ∫⁻ t in Ioi s, G t = ∫⁻ t in Ioi s,
      ENNReal.ofReal (t ^ (-(a + 1) / 2)) * (ENNReal.ofReal (t ^ ((a + 1) / 2)) * G t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hs.trans ht
    change G t = _
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht0,
      show -(a + 1) / 2 + (a + 1) / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi s))
    Real.HolderConjugate.two_two
    (f := fun t => ENNReal.ofReal (t ^ (-(a + 1) / 2)))
    (g := fun t => ENNReal.ofReal (t ^ ((a + 1) / 2)) * G t)
    (by fun_prop) ((by fun_prop : AEMeasurable (fun t : ℝ => ENNReal.ofReal (t ^ ((a + 1) / 2)))
      (volume.restrict (Ioi s))).mul hG')
  have h3 : ∫⁻ t in Ioi s, ENNReal.ofReal (t ^ (-(a + 1) / 2)) ^ (2 : ℝ) =
      ENNReal.ofReal (a⁻¹ * s ^ (-a)) := by
    rw [← lintegral_Ioi_rpow ha hs]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hs.trans ht
    change ENNReal.ofReal _ ^ (2 : ℝ) = ENNReal.ofReal _
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul ht0.le]
    congr 2; ring
  have h4 : ∫⁻ t in Ioi s, (ENNReal.ofReal (t ^ ((a + 1) / 2)) * G t) ^ (2 : ℝ) =
      ∫⁻ t in Ioi s, ENNReal.ofReal (t ^ (a + 1)) * G t ^ 2 := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hs.trans ht
    change (ENNReal.ofReal _ * _) ^ (2 : ℝ) = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul ht0.le,
      ENNReal.rpow_ofNat]
    congr 3; ring
  rw [h3, h4] at h2
  rw [h1]
  refine (pow_le_pow_left' h2 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

/-- **Hardy's inequality** in `L²(ds/s)`: if `A(s) ≤ ∫_s^∞ G(t) dt`, then
`∫ (s^a A)² ds/s ≤ a⁻² ∫ (t^{a+1} G)² dt/t` for `a > 0`. -/
theorem lintegral_hardy_le {a : ℝ} (ha : 0 < a) {A G : ℝ → ℝ≥0∞}
    (hG : AEMeasurable G (volume.restrict (Ioi 0)))
    (h : ∀ s, 0 < s → A s ≤ ∫⁻ t in Ioi s, G t) :
    ∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal (s ^ a) * A s) ^ 2 * ENNReal.ofReal s⁻¹ ≤
      ENNReal.ofReal a⁻¹ ^ 2 *
        ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal (t ^ (a + 1)) * G t) ^ 2 * ENNReal.ofReal t⁻¹ := by
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (a + 1)) * G t ^ 2 with hw
  have hwm : AEMeasurable w (volume.restrict (Ioi 0)) :=
    (by fun_prop : AEMeasurable (fun t : ℝ => ENNReal.ofReal (t ^ (a + 1)))
      (volume.restrict (Ioi 0))).mul (hG.pow_const 2)
  set k : ℝ → ℝ → ℝ≥0∞ := fun s t =>
    {q : ℝ × ℝ | q.1 < q.2}.indicator (fun q => ENNReal.ofReal (q.1 ^ (a - 1)) * w q.2) (s, t)
    with hk
  have hkm : AEMeasurable (Function.uncurry k)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine AEMeasurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd)
    exact ((by fun_prop : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.1 ^ (a - 1)))
      ).aemeasurable.mul hwm.comp_snd
  have h1 : ∀ s ∈ Ioi (0 : ℝ), (ENNReal.ofReal (s ^ a) * A s) ^ 2 * ENNReal.ofReal s⁻¹ ≤
      ENNReal.ofReal a⁻¹ * ∫⁻ t in Ioi 0, k s t := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have h2 : ∫⁻ t in Ioi 0, k s t = ENNReal.ofReal (s ^ (a - 1)) * ∫⁻ t in Ioi s, w t := by
      have h3 : k s = (Ioi s).indicator fun t => ENNReal.ofReal (s ^ (a - 1)) * w t := by
        funext t; simp only [hk, indicator, mem_ofPred_eq, mem_Ioi]
      rw [h3, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.2 (Ioi_subset_Ioi hs0.le), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [h2]
    calc (ENNReal.ofReal (s ^ a) * A s) ^ 2 * ENNReal.ofReal s⁻¹
        ≤ (ENNReal.ofReal (s ^ a) * ∫⁻ t in Ioi s, G t) ^ 2 * ENNReal.ofReal s⁻¹ := by
          gcongr; exact h s hs0
      _ ≤ ENNReal.ofReal (s ^ a) ^ 2 * (ENNReal.ofReal (a⁻¹ * s ^ (-a)) *
            ∫⁻ t in Ioi s, w t) * ENNReal.ofReal s⁻¹ := by
          rw [mul_pow]; gcongr; exact sq_lintegral_Ioi_le ha hs0 hG
      _ = (ENNReal.ofReal (s ^ a) ^ 2 * ENNReal.ofReal (a⁻¹ * s ^ (-a)) * ENNReal.ofReal s⁻¹) *
            ∫⁻ t in Ioi s, w t := by ring
      _ = _ := by
          rw [← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.rpow_sub_one hs0.ne', Real.rpow_neg hs0.le]
          field_simp
  have h4 : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ s in Ioi 0, k s t = ENNReal.ofReal a⁻¹ *
      ((ENNReal.ofReal (t ^ (a + 1)) * G t) ^ 2 * ENNReal.ofReal t⁻¹) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h3 : (fun s => k s t) =
        (Iio t).indicator fun s => ENNReal.ofReal (s ^ (a - 1)) * w t := by
      funext s; simp only [hk, indicator, mem_ofPred_eq, mem_Iio]
    rw [h3, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio, lintegral_mul_const _ (by fun_prop),
      setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_Ioc_rpow ha ht0, hw]
    calc _ = (ENNReal.ofReal (a⁻¹ * t ^ a) * ENNReal.ofReal (t ^ (a + 1))) * G t ^ 2 := by ring
      _ = (ENNReal.ofReal a⁻¹ * ENNReal.ofReal (t ^ (a + 1)) ^ 2 * ENNReal.ofReal t⁻¹) *
            G t ^ 2 := by
          congr 1
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.rpow_add_one ht0.ne']
          field_simp
      _ = _ := by ring
  calc _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * ∫⁻ t in Ioi 0, k s t :=
        setLIntegral_mono' measurableSet_Ioi h1
    _ = ENNReal.ofReal a⁻¹ * ∫⁻ t in Ioi 0, ∫⁻ s in Ioi 0, k s t := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hkm]
    _ = _ := by
        rw [setLIntegral_congr_fun measurableSet_Ioi h4,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sq, mul_assoc]

/-! ### The dissipation identity -/

private lemma dHeatKernel_neg (j : Fin 2) (t : ℝ) (z : Plane) :
    dHeatKernel j t (-z) = -dHeatKernel j t z := by
  simp only [dHeatKernel, heatKernel_neg, PiLp.neg_apply]
  ring

private lemma integrable_dHeatKernel_pair {t : ℝ} (ht : 0 < t) (j : Fin 2) {u v : Plane → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun q : Plane × Plane => ⟪dHeatKernel j t (q.1 - q.2) • u q.2, v q.1⟫)
      (volume.prod volume) := by
  have hk := (integrable_dHeatKernel ht j).norm
  have h1 := (hu.integrable_norm_pow two_ne_zero).convolution_integrand
    (ContinuousLinearMap.mul ℝ ℝ) hk
  have h2 := ((hv.integrable_norm_pow two_ne_zero).convolution_integrand
    (ContinuousLinearMap.mul ℝ ℝ) hk).swap
  have hm : AEStronglyMeasurable
      (fun q : Plane × Plane => ⟪dHeatKernel j t (q.1 - q.2) • u q.2, v q.1⟫)
      (volume.prod volume) :=
    (((continuous_dHeatKernel j t).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.smul
        hu.aestronglyMeasurable.comp_snd).inner hv.aestronglyMeasurable.comp_fst
  refine (h1.add h2).mono' hm (Eventually.of_forall fun q => ?_)
  simp only [Pi.add_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
    ContinuousLinearMap.mul_apply']
  rw [show q.2 - q.1 = -(q.1 - q.2) by abel, dHeatKernel_neg, norm_neg]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_smul]
  have h3 : ‖u q.2‖ * ‖v q.1‖ ≤ ‖u q.2‖ ^ 2 + ‖v q.1‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u q.2‖ - ‖v q.1‖), sq_nonneg (‖u q.2‖), sq_nonneg (‖v q.1‖)]
  calc ‖dHeatKernel j t (q.1 - q.2)‖ * ‖u q.2‖ * ‖v q.1‖
      = ‖dHeatKernel j t (q.1 - q.2)‖ * (‖u q.2‖ * ‖v q.1‖) := by ring
    _ ≤ ‖dHeatKernel j t (q.1 - q.2)‖ * (‖u q.2‖ ^ 2 + ‖v q.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = _ := by ring

/-- `∂_j e^{tΔ}` is skew-adjoint on `L²`. -/
theorem integral_inner_dheat {t : ℝ} (ht : 0 < t) (j : Fin 2) {u v : Plane → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ∫ x, ⟪dheat j t u x, v x⟫ = -∫ x, ⟪u x, dheat j t v x⟫ := by
  have hau := heatAdm_of_memLp one_le_two hu
  have hav := heatAdm_of_memLp one_le_two hv
  have h1 : ∀ x, ⟪dheat j t u x, v x⟫ = ∫ y, ⟪dHeatKernel j t (x - y) • u y, v x⟫ := fun x => by
    rw [real_inner_comm, dheat, ← integral_inner (integrable_dHeatKernel_smul hau j ht x)]
    simp only [real_inner_comm]
  have h2 : ∀ y, ∫ x, ⟪dHeatKernel j t (x - y) • u y, v x⟫ = -⟪u y, dheat j t v y⟫ := fun y => by
    rw [dheat, ← integral_inner (integrable_dHeatKernel_smul hav j ht y), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [show x - y = -(y - x) by abel, dHeatKernel_neg]
    ring
  simp_rw [h1]
  rw [integral_integral_swap (integrable_dHeatKernel_pair ht j hu hv), ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall h2)

/-- The Laplacian of `e^{sΔ} u`, which is also its time derivative. -/
@[expose] noncomputable def lapHeat (u : Plane → ℂ) (s : ℝ) (x : Plane) : ℂ :=
  ∑ j, iterD e [j, j] (heat s u) x

private lemma hasDerivAt_heat_lapHeat {u : Plane → ℂ} (hu : HeatAdm u) {s : ℝ} (hs : 0 < s)
    (x : Plane) : HasDerivAt (fun s => heat s u x) (lapHeat u s x) s :=
  hasDerivAt_heat_time hu hs x

theorem continuousOn_lapHeat {u : Plane → ℂ} (hu : HeatAdm u) :
    ContinuousOn (fun q : ℝ × Plane => lapHeat u q.1 q.2) (Ioi 0 ×ˢ univ) :=
  continuousOn_finsetSum _ fun j _ => (contDiffOn_iterD_heat hu [j, j]).continuousOn

theorem continuousOn_lapHeat_time {u : Plane → ℂ} (hu : HeatAdm u) (x : Plane) :
    ContinuousOn (fun s : ℝ => lapHeat u s x) (Ioi 0) :=
  ContinuousOn.comp (g := fun q : ℝ × Plane => lapHeat u q.1 q.2) (f := fun s : ℝ => (s, x))
    (t := Ioi 0 ×ˢ univ) (continuousOn_lapHeat hu) (Continuous.prodMk_left x).continuousOn
    fun _ hs => ⟨hs, mem_univ x⟩

theorem memLp_lapHeat {u : Plane → ℂ} (hu : MemLp u 2 volume) {p : ℝ≥0∞} (hp : 2 ≤ p)
    {s : ℝ} (hs : 0 < s) : MemLp (lapHeat u s) p volume := by
  have := memLp_finsetSum' (μ := volume) (p := p) Finset.univ (f := fun j : Fin 2 =>
    iterD e [j, j] (heat s u)) fun j _ => memLp_iterD_heat [j, j] one_le_two hp hu hs
  convert this using 1
  funext x
  simp [lapHeat]

private lemma eLpNorm_inner_le {u v : Plane → ℂ} (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume) :
    eLpNorm (fun x => ⟪u x, v x⟫) 1 volume ≤ eLpNorm u 2 volume * eLpNorm v 2 volume := by
  refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (p := 2) (q := 2) (r := 1)
    (fun a b : ℂ => ⟪a, b⟫) 1 (fun hf hg => hf.inner hg) hu hv
    (Eventually.of_forall fun x => ?_)).trans_eq (by rw [one_mul])
  rw [one_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)

private lemma integrable_inner_of_memLp {u v : Plane → ℂ} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) : Integrable (fun x => ⟪u x, v x⟫) := by
  rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
  exact (eLpNorm_inner_le hu.aestronglyMeasurable hv.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top hu.eLpNorm_lt_top hv.eLpNorm_lt_top)

private lemma integral_norm_inner_le {u v : Plane → ℂ} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) : ∫ x, ‖⟪u x, v x⟫‖ ≤
      (eLpNorm u 2 volume).toReal * (eLpNorm v 2 volume).toReal := by
  have h := eLpNorm_inner_le hu.aestronglyMeasurable hv.aestronglyMeasurable
  have hi := integrable_inner_of_memLp hu hv
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable] at h
  rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top hu.eLpNorm_ne_top hv.eLpNorm_ne_top) h

/-- The dissipation at time `s/2` is `-⟨u, ∂_s e^{sΔ} u⟩`. -/
private lemma sum_integral_sq_eq {u : Plane → ℂ} (hu : MemLp u 2 volume) {s : ℝ} (hs : 0 < s) :
    ∑ j, ∫ x, ‖iterD e [j] (heat (s / 2) u) x‖ ^ 2 = -∫ x, ⟪u x, lapHeat u s x⟫ := by
  have hau := heatAdm_of_memLp one_le_two hu
  have hs2 : 0 < s / 2 := by positivity
  have h1 : ∀ j, ∫ x, ‖iterD e [j] (heat (s / 2) u) x‖ ^ 2 =
      -∫ x, ⟪u x, iterD e [j, j] (heat s u) x⟫ := by
    intro j
    have hD : iterD e [j] (heat (s / 2) u) = dheat j (s / 2) u :=
      funext fun x => fderiv_heat_apply hau hs2 x j
    have hm : MemLp (dheat j (s / 2) u) 2 volume := by
      rw [← hD]; exact memLp_iterD_heat [j] one_le_two le_rfl hu hs2
    have h2 : dheat j (s / 2) (dheat j (s / 2) u) = iterD e [j, j] (heat s u) := by
      funext x
      rw [← fderiv_heat_apply (heatAdm_of_memLp one_le_two hm) hs2, ← hD,
        ← iterD_heat_add [j] one_le_two hu hs2 hs2, add_halves]
      rfl
    rw [hD, ← h2, ← integral_inner_dheat hs2 j hu hm]
    simp only [real_inner_self_eq_norm_sq]
  simp_rw [h1, Finset.sum_neg_distrib]
  rw [← integral_finsetSum]
  · simp only [lapHeat, inner_sum]
  · exact fun j _ => integrable_inner_of_memLp hu (memLp_iterD_heat [j, j] one_le_two le_rfl hu hs)

private lemma integrable_inner_lapHeat {u : Plane → ℂ} (hu : MemLp u 2 volume) {a b : ℝ}
    (ha : 0 < a) : Integrable (fun q : ℝ × Plane => ⟪u q.2, lapHeat u q.1 q.2⟫)
      ((volume.restrict (Ioc a b)).prod volume) := by
  have hau := heatAdm_of_memLp one_le_two hu
  have hW : AEStronglyMeasurable (fun q : ℝ × Plane => lapHeat u q.1 q.2)
      ((volume.restrict (Ioc a b)).prod volume) := by
    have h := ((continuousOn_lapHeat hau).mono (prod_mono_left
      (fun s hs => ha.trans hs.1 : Ioc a b ⊆ Ioi 0))).aestronglyMeasurable
        (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Ioc.prod MeasurableSet.univ)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
  have hm : AEStronglyMeasurable (fun q : ℝ × Plane => ⟪u q.2, lapHeat u q.1 q.2⟫)
      ((volume.restrict (Ioc a b)).prod volume) := hu.aestronglyMeasurable.comp_snd.inner hW
  obtain ⟨C, hC⟩ := eLpNorm_iterD_heat_le (F := ℂ) 2
  set K := (eLpNorm u 2 volume).toReal
  rw [integrable_prod_iff hm]
  have hae : ∀ᵐ s ∂(volume.restrict (Ioc a b)), a < s :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => hs.1)
  refine ⟨hae.mono fun s hs => integrable_inner_of_memLp hu
    (memLp_lapHeat hu le_rfl (ha.trans hs)), ?_⟩
  refine Integrable.of_bound (C := K * (2 * (C * a⁻¹ * K))) hm.norm.integral_prod_right'
    (hae.mono fun s hs => ?_)
  have hs0 := ha.trans hs
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (integral_norm_inner_le hu (memLp_lapHeat hu le_rfl hs0)).trans
    (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  have h1 : eLpNorm (lapHeat u s) 2 volume ≤
      ∑ _j : Fin 2, C * ENNReal.ofReal a⁻¹ * eLpNorm u 2 volume := by
    have h2 : lapHeat u s = ∑ j, iterD e [j, j] (heat s u) := by
      funext x; simp [lapHeat]
    rw [h2]
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (hC [j, j] rfl 2 2 u s one_le_two le_rfl hu hs0).trans ?_
    gcongr
    rw [sub_self, neg_zero, zero_sub, Nat.cast_ofNat, div_self two_ne_zero, Real.rpow_neg_one]
    exact inv_anti₀ ha hs.le
  have h3 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      hu.eLpNorm_ne_top) h1
  simpa [K, ENNReal.toReal_ofReal (inv_nonneg.2 ha.le)] using h3

theorem integrableOn_lapHeat_time {u : Plane → ℂ} (hau : HeatAdm u) {a : ℝ} (b : ℝ) (ha : 0 < a)
    (x : Plane) : IntegrableOn (fun s => lapHeat u s x) (Ioc a b) :=
  (((continuousOn_lapHeat_time hau x).mono fun _ hs => ha.trans_le hs.1 :
    ContinuousOn (fun s => lapHeat u s x) (Icc a b)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- `e^{bΔ} u - e^{aΔ} u = ∫_a^b Δ e^{sΔ} u ds`. -/
theorem integral_lapHeat {u : Plane → ℂ} (hau : HeatAdm u) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (x : Plane) : ∫ s in Ioc a b, lapHeat u s x = heat b u x - heat a u x := by
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => heat s u x)
    (fun s hs => ?_) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (integrableOn_lapHeat_time hau b ha x))
  rw [uIcc_of_le hab] at hs
  exact hasDerivAt_heat_lapHeat hau (ha.trans_le hs.1) x

private lemma integral_inner_lapHeat {u : Plane → ℂ} (hau : HeatAdm u) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (x : Plane) :
    ∫ s in Ioc a b, ⟪u x, lapHeat u s x⟫ = ⟪u x, heat b u x - heat a u x⟫ := by
  rw [integral_inner (𝕜 := ℝ) (integrableOn_lapHeat_time hau b ha x), integral_lapHeat hau ha hab]

private lemma dissipation_Ioc {u : Plane → ℂ} (hu : MemLp u 2 volume) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    ∫⁻ s in Ioc a b, ∑ j, eLpNorm (iterD e [j] (heat (s / 2) u)) 2 volume ^ 2 ≤
      2 * eLpNorm u 2 volume ^ 2 := by
  have hau := heatAdm_of_memLp one_le_two hu
  have hb := ha.trans_le hab
  set K := (eLpNorm u 2 volume).toReal with hK
  have hH := integrable_inner_lapHeat hu (b := b) ha
  have h1 : ∀ s ∈ Ioc a b, ∑ j, eLpNorm (iterD e [j] (heat (s / 2) u)) 2 volume ^ 2 =
      ENNReal.ofReal (-∫ x, ⟪u x, lapHeat u s x⟫) := by
    intro s hs
    have hs0 : 0 < s := ha.trans hs.1
    rw [← sum_integral_sq_eq hu hs0, ENNReal.ofReal_sum_of_nonneg
      fun j _ => integral_nonneg fun x => by positivity]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm := memLp_iterD_heat [j] one_le_two le_rfl hu (half_pos hs0)
    rw [ofReal_integral_eq_lintegral_ofReal (hm.integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun x => by positivity),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hm.aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp [ENNReal.ofReal_pow]
  have h2 : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun s => -∫ x, ⟪u x, lapHeat u s x⟫ := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    change 0 ≤ -∫ x, ⟪u x, lapHeat u s x⟫
    rw [← sum_integral_sq_eq hu (ha.trans hs.1)]
    exact Finset.sum_nonneg fun j _ => integral_nonneg fun x => by positivity
  have h3 := integral_inner_lapHeat hau ha hab
  have hma := memLp_heat ha one_le_two le_rfl hu
  have hmb := memLp_heat hb one_le_two le_rfl hu
  have hE : Integrable (fun s => -∫ x, ⟪u x, lapHeat u s x⟫) (volume.restrict (Ioc a b)) :=
    hH.integral_prod_left.neg
  rw [setLIntegral_congr_fun measurableSet_Ioc h1,
    ← ofReal_integral_eq_lintegral_ofReal hE h2, integral_neg, integral_integral_swap hH]
  simp_rw [h3]
  have h4 : -∫ x, ⟪u x, heat b u x - heat a u x⟫ ≤ K * (2 * K) := by
    refine (neg_le_abs _).trans ((norm_integral_le_integral_norm _).trans
      ((integral_norm_inner_le hu (hmb.sub hma)).trans
        (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)))
    have h5 : eLpNorm (heat b u - heat a u) 2 volume ≤
        eLpNorm u 2 volume + eLpNorm u 2 volume :=
      (eLpNorm_sub_le one_le_two).trans
        (add_le_add (eLpNorm_heat_le_self hu.aestronglyMeasurable hb one_le_two)
          (eLpNorm_heat_le_self hu.aestronglyMeasurable ha one_le_two))
    have h6 := ENNReal.toReal_mono (by have := hu.eLpNorm_ne_top; finiteness) h5
    rwa [ENNReal.toReal_add hu.eLpNorm_ne_top hu.eLpNorm_ne_top, ← two_mul] at h6
  refine (ENNReal.ofReal_le_ofReal h4).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul zero_le_two, hK,
    ENNReal.ofReal_toReal hu.eLpNorm_ne_top, ENNReal.ofReal_ofNat]
  ring

/-- **Dissipation estimate**: `∫₀^∞ Σ_j ‖∂_j e^{(s/2)Δ} u‖₂² ds ≤ 2 ‖u‖₂²`. -/
theorem lintegral_dissipation_le {u : Plane → ℂ} (hu : MemLp u 2 volume) :
    ∫⁻ s in Ioi (0 : ℝ), ∑ j, eLpNorm (iterD e [j] (heat (s / 2) u)) 2 volume ^ 2 ≤
      2 * eLpNorm u 2 volume ^ 2 := by
  have h1 : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1) := by
    ext s
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun hs => ?_, fun ⟨n, hn, _⟩ => lt_trans (by positivity) hn⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max s s⁻¹)
    refine ⟨n, ?_, ((le_max_left _ _).trans hn.le).trans (by linarith)⟩
    exact inv_lt_of_inv_lt₀ hs (((le_max_right _ _).trans_lt hn).trans (by linarith))
  have h2 : Monotone fun n : ℕ => Ioc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1) := by
    intro m n hmn
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact Ioc_subset_Ioc (by gcongr) (by gcongr)
  rw [h1, setLIntegral_iUnion_of_directed _ h2.directed_le]
  refine iSup_le fun n => dissipation_Ioc hu (by positivity) ?_
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  exact (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)

/-! ### Measurability in time -/

/-- `s ↦ ‖∂_J e^{sΔ} u‖_p` is measurable on `(0, ∞)`. -/
theorem aemeasurable_eLpNorm_iterD_heat {u : Plane → ℂ} (hu : HeatAdm u) (J : List (Fin 2))
    (p : ℝ≥0∞) : AEMeasurable (fun s => eLpNorm (iterD e J (heat s u)) p volume)
      (volume.restrict (Ioi 0)) := by
  rw [aemeasurable_restrict_iff_comap_subtype measurableSet_Ioi]
  refine Measurable.aemeasurable (measurable_of_Iic fun c => IsClosed.measurableSet ?_)
  refine IsSeqClosed.isClosed fun σ s hσ hs => ?_
  have hm : ∀ t : Ioi (0 : ℝ), AEStronglyMeasurable (iterD e J (heat t u)) volume := fun t =>
    (contDiff_iterD_heat hu J t.2).continuous.aestronglyMeasurable
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun n => iterD e J (heat (σ n) u))
    (Eventually.of_forall hσ) (fun n => hm _) (hm _) (Eventually.of_forall fun x => ?_)
  have hc : ContinuousAt (fun t : ℝ => iterD e J (heat t u) x) s :=
    ((contDiffOn_iterD_heat hu J).continuousOn.comp (Continuous.prodMk_left x).continuousOn
      fun t ht => ⟨ht, mem_univ x⟩).continuousAt (Ioi_mem_nhds s.2)
  exact hc.tendsto.comp ((continuous_subtypeVal.tendsto s).comp hs)

/-! ### Recovering `e^{sΔ} u` from its Laplacian -/

/-- `|e^{sΔ} u(x)| ≤ ∫_s^∞ |Δ e^{tΔ} u(x)| dt`. -/
theorem eNorm_heat_le_lintegral {u : Plane → ℂ} (hu : MemLp u 2 volume) {s : ℝ} (hs : 0 < s)
    (x : Plane) : ‖heat s u x‖ₑ ≤ ∫⁻ t in Ioi s, ‖lapHeat u t x‖ₑ := by
  have hau := heatAdm_of_memLp one_le_two hu
  have h1 : ∀ T, s ≤ T → ‖heat s u x‖ₑ ≤
      ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) * eLpNorm u 2 volume +
        ∫⁻ t in Ioi s, ‖lapHeat u t x‖ₑ := by
    intro T hT
    have h2 : heat s u x = heat T u x - ∫ t in Ioc s T, lapHeat u t x := by
      rw [integral_lapHeat hau hs hT]; abel
    have h3 := enorm_heat_le_eLpNorm (hs.trans_le hT) one_le_two hu.aestronglyMeasurable x
    rw [h2]
    refine eNorm_sub_le.trans (add_le_add ?_ ?_)
    · simpa using h3
    · exact (eNorm_integral_le_lintegral_eNorm _).trans
        (lintegral_mono_set Ioc_subset_Ioi_self)
  have h2 : Tendsto (fun T : ℝ => ENNReal.ofReal (T ^ (-(1 / 2) : ℝ)) * eLpNorm u 2 volume +
      ∫⁻ t in Ioi s, ‖lapHeat u t x‖ₑ) atTop (𝓝 (0 * eLpNorm u 2 volume +
        ∫⁻ t in Ioi s, ‖lapHeat u t x‖ₑ)) := by
    refine (ENNReal.Tendsto.mul_const ?_ (Or.inr hu.eLpNorm_ne_top)).add_const _
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_rpow_neg_atTop (by norm_num))
  rw [zero_mul, zero_add] at h2
  exact ge_of_tendsto h2 ((eventually_ge_atTop s).mono h1)

/-- `‖e^{sΔ} u‖_p ≤ ∫_s^∞ ‖Δ e^{tΔ} u‖_p dt`. -/
theorem eLpNorm_heat_le_lintegral {u : Plane → ℂ} (hu : MemLp u 2 volume) {p : ℝ≥0∞} (hp : 2 ≤ p)
    {s : ℝ} (hs : 0 < s) : eLpNorm (heat s u) p volume ≤
      ∫⁻ t in Ioi s, eLpNorm (lapHeat u t) p volume := by
  have hau := heatAdm_of_memLp one_le_two hu
  have hcont : ∀ t, 0 < t → Continuous (lapHeat u t) := fun t ht =>
    continuous_finsetSum _ fun j _ => (contDiff_iterD_heat hau [j, j] ht).continuous
  by_cases hpt : p = ⊤
  · subst hpt
    rw [eLpNorm_exponent_top (continuous_heat hau hs).aestronglyMeasurable]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
    refine (eNorm_heat_le_lintegral hu hs x).trans
      (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
    exact eNorm_le_eLpNorm_top (hcont t (hs.trans ht)) x
  · refine eLpNorm_le_lintegral_eLpNorm (ENNReal.one_lt_two.trans_le hp) hpt
      (memLp_heat hs one_le_two hp hu) ?_ ?_ (Eventually.of_forall (eNorm_heat_le_lintegral hu hs))
    · have h := ((continuousOn_lapHeat hau).mono (prod_mono_left
        (Ioi_subset_Ioi hs.le))).aestronglyMeasurable
          (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
          (measurableSet_Ioi.prod MeasurableSet.univ)
      rw [← Measure.prod_restrict, Measure.restrict_univ] at h
      exact h.eNorm
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
        (hcont t (hs.trans ht)).aestronglyMeasurable)

end Magnetic.Heat
