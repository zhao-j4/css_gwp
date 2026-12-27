module

public import css_gwp.Magnetic.Analysis.WeakDeriv.Mollify
import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mollification of gauge functions

If `χ` has weak derivatives `dχ k ∈ L⁴(ℝ²)`, then `moll n χ → χ` uniformly, up to a null set, and
the derivatives of `moll n χ` are the mollifications of the weak derivatives.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- The classical derivative of a mollification is the mollification of the weak derivative. -/
theorem fderiv_moll_eq {v : Plane} {f g : Plane → ℝ} (h : HasWeakDeriv univ v f g) (n : ℕ)
    (x : Plane) : fderiv ℝ (moll n f) x v = moll n g x := by
  set r := (mollifierBump Plane n).rOut with hr
  have hr0 : 0 < r := (mollifierBump Plane n).rOut_pos
  set S : Set Plane := closedBall x (r + 1) with hS
  have hsub : ∀ y ∈ ball x 1, ball y r ⊆ S := fun y hy z hz => by
    rw [hS, mem_closedBall]
    have h1 := dist_triangle z y x
    rw [mem_ball] at hy hz
    linarith
  have h1 := h.fderiv_moll_indicator (S := S) (isCompact_closedBall _ _) (subset_univ _) (n := n)
    (x := x) (closedBall_subset_closedBall (by linarith))
  have h2 : moll n (S.indicator f) =ᶠ[𝓝 x] moll n f := by
    filter_upwards [ball_mem_nhds x one_pos] with y hy
    rw [moll_indicator_eq (hsub y hy), moll_apply]
  rw [h2.fderiv_eq] at h1
  rw [h1, moll_indicator_eq (hsub x (mem_ball_self one_pos)), moll_apply]

private lemma gm_lintegral_comp {F : Plane → ℝ≥0∞} (hF : Measurable F) (x : Plane) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ y, F (x - t • y) = ENNReal.ofReal ((t ^ 2)⁻¹) * ∫⁻ z, F z := by
  have h1 : Measurable fun y : Plane => F (x - y) := hF.comp (measurable_const.sub measurable_id)
  have h2 := lintegral_map (μ := (volume : Measure Plane)) h1 (measurable_const_smul t)
  rw [Measure.map_addHaar_smul volume ht.ne', lintegral_smul_measure,
    lintegral_sub_left_eq_self F x] at h2
  rw [← h2, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]

/-- Morrey's estimate on a ball, in mean form. -/
private lemma gm_ball {F : Plane → ℝ≥0∞} (hF : Measurable F) (x : Plane) {r t : ℝ} (ht : 0 < t) :
    ∫⁻ y in ball (0 : Plane) r, F (x - t • y) ≤
      ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * eLpNorm F 4 volume *
        volume (ball (0 : Plane) r) ^ (3 / 4 : ℝ) := by
  have hm : Measurable fun y : Plane => F (x - t • y) :=
    hF.comp (measurable_const.sub (measurable_const_smul t))
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (ball (0 : Plane) r))
    (p := 1) (q := 4) (f := fun y => F (x - t • y)) (by norm_num) hm.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable, Measure.restrict_apply_univ] at h1
  have e : (1 / (1 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal) = (3 / 4 : ℝ) := by
    norm_num
  rw [e] at h1
  refine h1.trans (mul_le_mul_left ?_ _)
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_of_eq ?_)
  have h4 : ∀ G : Plane → ℝ≥0∞, Measurable G →
      eLpNorm G 4 volume = (∫⁻ y, G y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := fun G hG => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hG.aestronglyMeasurable]
    simp
  rw [h4 _ hm, h4 _ hF, gm_lintegral_comp (hF.pow_const _) x ht,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num)]
  congr 2
  rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le, ← Real.rpow_mul ht.le]
  norm_num

private lemma gm_integral_t : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) = 2 := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (Ioc 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := -(1 / 2)) (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- The constant in the Morrey estimate for mollifications. -/
@[expose] noncomputable def mollConst : ℝ≥0∞ :=
  8 * volume (ball (0 : Plane) 1) ^ (-(1 / 4) : ℝ)

theorem mollConst_ne_top : mollConst ≠ ⊤ := by
  refine ENNReal.mul_ne_top (by norm_num) ?_
  exact ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- `|moll n u - u| ≤ C r_n^{1/2} ‖Du‖₄` for smooth `u`. -/
private lemma gm_morrey_smooth {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) (n : ℕ) (x : Plane) :
    ‖moll n u x - u x‖ₑ ≤
      mollConst * ENNReal.ofReal ((mollifierBump Plane n).rOut ^ (1 / 2 : ℝ)) *
        eLpNorm (fun y => ‖fderiv ℝ u y‖ₑ) 4 volume := by
  set r := (mollifierBump Plane n).rOut with hr
  have hr0 : 0 < r := (mollifierBump Plane n).rOut_pos
  set F : Plane → ℝ≥0∞ := fun y => ‖fderiv ℝ u y‖ₑ with hF
  have hDc : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hFm : Measurable F := hDc.measurable.eNorm
  set V := volume (ball (0 : Plane) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hball : ∀ s : ℝ, 0 < s → volume (ball (0 : Plane) s) = ENNReal.ofReal (s ^ 2) * V := by
    intro s hs
    rw [Measure.addHaar_ball_of_pos volume (0 : Plane) hs, finrank_euclideanSpace_fin]
  set P : ℝ≥0∞ := (ENNReal.ofReal ((r / 2) ^ 2) * V)⁻¹ with hP
  have hρ : ∀ y : Plane, ‖(mollifier n y : ℝ)‖ₑ ≤ P := by
    intro y
    rw [Real.eNorm_of_nonneg (mollifier_nonneg n y)]
    have h1 := (mollifierBump Plane n).normed_le_div_measure_closedBall_rIn (μ := volume) y
    have hrIn : (mollifierBump Plane n).rIn = r / 2 := by
      simp only [hr, mollifierBump]
      rw [one_div, one_div, mul_inv]
      ring
    rw [hrIn] at h1
    have h2 : volume (closedBall (0 : Plane) (r / 2)) = ENNReal.ofReal ((r / 2) ^ 2) * V := by
      rw [Measure.addHaar_closedBall_eq_addHaar_ball, hball _ (by positivity)]
    have h3 : (0 : ℝ) < volume.real (closedBall (0 : Plane) (r / 2)) := by
      refine ENNReal.toReal_pos (measure_closedBall_pos _ _ (by positivity)).ne'
        measure_closedBall_lt_top.ne
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos h3, ENNReal.ofReal_one, one_div, Measure.real,
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, h2]
  have hint : Integrable fun y : Plane => (mollifier n y : ℝ) * u (x - y) :=
    ((contDiff_mollifier n).continuous.mul (hu.continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier n).mul_right
  have hρi : Integrable fun y : Plane => (mollifier n y : ℝ) :=
    (contDiff_mollifier n).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier n)
  have e1 : moll n u x - u x = ∫ y, (mollifier n y : ℝ) * (u (x - y) - u x) := by
    have h1 : moll n u x = ∫ y, (mollifier n y : ℝ) * u (x - y) := by
      rw [moll_apply]
      simp only [smul_eq_mul]
      rw [← integral_sub_left_eq_self (fun y : Plane => mollifier n y * u (x - y)) volume x]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp [sub_sub_cancel])
    simp only [mul_sub]
    rw [integral_sub hint (hρi.mul_const _), integral_mul_const, integral_mollifier, one_mul, h1]
  have hFTC : ∀ y : Plane, ‖y‖ ≤ r → ‖u (x - y) - u x‖ₑ ≤
      ENNReal.ofReal r * ∫⁻ t in Ioc (0 : ℝ) 1, F (x - t • y) := by
    intro y hy
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (x - t • y))
        (fderiv ℝ u (x - t • y) (-y)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => x - t • y) (-y) t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_sub x
      exact (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1
    have hc : Continuous fun t : ℝ => fderiv ℝ u (x - t • y) (-y) :=
      (hDc.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have h2 : u (x - y) - u x = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ u (x - t • y) (-y) := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          (hc.intervalIntegrable _ _)]
      simp
    rw [h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
    refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
    rw [mul_comm, eNorm_neg]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hy
  have h3 : ‖moll n u x - u x‖ₑ ≤ P * (ENNReal.ofReal r *
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in ball (0 : Plane) r, F (x - t • y)) := by
    have hm2 : Measurable fun q : Plane × ℝ => F (x - q.2 • q.1) :=
      hFm.comp (measurable_const.sub (measurable_snd.smul measurable_fst))
    rw [e1]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ y, ‖(mollifier n y : ℝ) * (u (x - y) - u x)‖ₑ
        ≤ ∫⁻ y, (ball (0 : Plane) r).indicator
            (fun y => P * (ENNReal.ofReal r * ∫⁻ t in Ioc (0 : ℝ) 1, F (x - t • y))) y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ ball (0 : Plane) r
          · rw [indicator_of_mem hy, eNorm_mul]
            exact mul_le_mul' (hρ y) (hFTC y (mem_ball_zero_iff.1 hy).le)
          · have : (mollifier n y : ℝ) = 0 := by
              rw [← Function.notMem_support, support_mollifier]
              exact hy
            simp [this]
      _ = P * (ENNReal.ofReal r *
            ∫⁻ y in ball (0 : Plane) r, ∫⁻ t in Ioc (0 : ℝ) 1, F (x - t • y)) := by
          have hmi : Measurable fun y : Plane => ∫⁻ t in Ioc (0 : ℝ) 1, F (x - t • y) :=
            Measurable.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1)) hm2
          have hmj : Measurable fun y : Plane =>
              ENNReal.ofReal r * ∫⁻ t in Ioc (0 : ℝ) 1, F (x - t • y) := hmi.const_mul _
          rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _ hmj,
            lintegral_const_mul _ hmi]
      _ = _ := by rw [lintegral_lintegral_swap hm2.aemeasurable]
  have h4 : ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in ball (0 : Plane) r, F (x - t • y) ≤
      2 * (eLpNorm F 4 volume * volume (ball (0 : Plane) r) ^ (3 / 4 : ℝ)) := by
    calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in ball (0 : Plane) r, F (x - t • y)
        ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
            (eLpNorm F 4 volume * volume (ball (0 : Plane) r) ^ (3 / 4 : ℝ)) := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
          rw [← mul_assoc]
          exact gm_ball hFm x ht.1
      _ = _ := by
          have hmt : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) :=
            (measurable_id.pow_const _).ennreal_ofReal
          rw [lintegral_mul_const _ hmt, gm_integral_t]
  refine h3.trans ((mul_le_mul_right (mul_le_mul_right h4 _) _).trans (le_of_eq ?_))
  have key : P * ENNReal.ofReal r * volume (ball (0 : Plane) r) ^ (3 / 4 : ℝ) =
      4 * V ^ (-(1 / 4) : ℝ) * ENNReal.ofReal (r ^ (1 / 2 : ℝ)) := by
    have hr2 : (0 : ℝ) < r ^ 2 := by positivity
    have e2 : ENNReal.ofReal ((r / 2) ^ 2) = ENNReal.ofReal (r ^ 2) * 4⁻¹ := by
      rw [show (r / 2) ^ 2 = r ^ 2 * 4⁻¹ by ring, ENNReal.ofReal_mul hr2.le,
        ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    have e3 : P = 4 * (ENNReal.ofReal ((r ^ 2)⁻¹) * V⁻¹) := by
      rw [hP, e2, ENNReal.mul_inv (Or.inr hVt) (Or.inr hV0),
        ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num)), inv_inv,
        ENNReal.ofReal_inv_of_pos hr2]
      ring
    have e4 : ENNReal.ofReal ((r ^ 2)⁻¹) * ENNReal.ofReal r *
        ENNReal.ofReal (r ^ 2) ^ (3 / 4 : ℝ) = ENNReal.ofReal (r ^ (1 / 2 : ℝ)) := by
      rw [ENNReal.ofReal_rpow_of_pos hr2, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_natCast r 2, ← Real.rpow_neg hr0.le, ← Real.rpow_mul hr0.le]
      conv_lhs => enter [1, 2]; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
      norm_num
    have e5 : V⁻¹ * V ^ (3 / 4 : ℝ) = V ^ (-(1 / 4) : ℝ) := by
      rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hV0 hVt]
      norm_num
    rw [e3, hball r hr0, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← e4, ← e5]
    ring
  unfold mollConst
  rw [← hV]
  calc P * (ENNReal.ofReal r * (2 * (eLpNorm F 4 volume *
        volume (ball (0 : Plane) r) ^ (3 / 4 : ℝ))))
      = 2 * eLpNorm F 4 volume *
          (P * ENNReal.ofReal r * volume (ball (0 : Plane) r) ^ (3 / 4 : ℝ)) := by ring
    _ = 8 * V ^ (-(1 / 4) : ℝ) * ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * eLpNorm F 4 volume := by
        rw [key]
        ring

private lemma gm_norm_le (L : Plane →L[ℝ] ℝ) : ‖L‖ ≤ ‖L (e 0)‖ + ‖L (e 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = v 0 • e 0 + v 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e]
  have h0 : ∀ i, ‖v i‖ ≤ ‖v‖ := fun i => PiLp.norm_apply_le v i
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_comm ‖L (e 0)‖, mul_comm ‖L (e 1)‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (h0 0) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (h0 1) (norm_nonneg _))

/-- Morrey's estimate: if the weak derivatives of `χ` are in `L⁴`, then
`|moll n χ - χ| ≤ C r_n^{1/2} ‖∇χ‖₄` almost everywhere. -/
theorem ae_enorm_moll_sub_le {χ : Plane → ℝ} {dχ : Fin 2 → Plane → ℝ}
    (h : ∀ k, HasWeakDeriv univ (e k) χ (dχ k)) (h4 : ∀ k, MemLp (dχ k) 4 volume) (n : ℕ) :
    ∀ᵐ x, ‖moll n χ x - χ x‖ₑ ≤
      mollConst * ENNReal.ofReal ((mollifierBump Plane n).rOut ^ (1 / 2 : ℝ)) *
        ∑ k, eLpNorm (dχ k) 4 volume := by
  have hχ : LocallyIntegrable χ := locallyIntegrableOn_univ.1 (h 0).1
  have hsm : ∀ m, ContDiff ℝ ∞ (moll m χ) := fun m => contDiff_moll m hχ
  have hD : ∀ m, eLpNorm (fun y => ‖fderiv ℝ (moll m χ) y‖ₑ) 4 volume ≤
      ∑ k, eLpNorm (dχ k) 4 volume := by
    intro m
    have hc : ∀ k, Continuous (moll m (dχ k)) := fun k =>
      (contDiff_moll m ((h4 k).locallyIntegrable (by norm_num))).continuous
    have hmD : Measurable fun y => ‖fderiv ℝ (moll m χ) y‖ₑ :=
      ((hsm m).continuous_fderiv (by simp)).measurable.eNorm
    have h1 : eLpNorm (fun y => ‖fderiv ℝ (moll m χ) y‖ₑ) 4 volume ≤
        eLpNorm (fun y => ‖moll m (dχ 0) y‖ + ‖moll m (dχ 1) y‖) 4 volume := by
      refine eLpNorm_mono_eNorm_ae hmD.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [eNorm_eq_self, Real.eNorm_of_nonneg (by positivity), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((gm_norm_le _).trans_eq ?_)
      rw [fderiv_moll_eq (h 0), fderiv_moll_eq (h 1)]
    refine h1.trans ((eLpNorm_add_le (by norm_num)).trans ?_)
    rw [Fin.sum_univ_two, eLpNorm_norm (moll m (dχ 0)) (hc 0).aestronglyMeasurable,
      eLpNorm_norm (moll m (dχ 1)) (hc 1).aestronglyMeasurable]
    exact add_le_add (eLpNorm_moll_le (by norm_num) (by norm_num) m (h4 0))
      (eLpNorm_moll_le (by norm_num) (by norm_num) m (h4 1))
  filter_upwards [ae_tendsto_moll hχ] with x hx
  have hlim : Tendsto (fun m => moll n (moll m χ) x) atTop (𝓝 (moll n χ x)) := by
    set S : Set Plane := closedBall x 3 with hS
    have hχS : MemLp (S.indicator χ) 1 volume := by
      rw [memLp_one_iff_integrable, integrable_indicator_iff measurableSet_closedBall]
      exact hχ.integrableOn_isCompact (isCompact_closedBall _ _)
    have hr1 : ∀ m, (mollifierBump Plane m).rOut ≤ 1 := by
      intro m
      simp only [mollifierBump]
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hmem : ∀ m y, y ∈ ball x 1 → moll m χ y = moll m (S.indicator χ) y := by
      intro m y hy
      rw [moll_indicator_eq, moll_apply]
      intro z hz
      rw [hS, mem_closedBall]
      have h1 := dist_triangle z y x
      rw [mem_ball] at hy hz
      linarith [hr1 m]
    have hmemχ : ∀ y, y ∈ ball x 1 → χ y = S.indicator χ y := by
      intro y hy
      rw [indicator_of_mem]
      exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) hy
    set r := (mollifierBump Plane n).rOut with hr
    have hρc : Continuous fun y : Plane => (mollifier n (x - y) : ℝ) :=
      (contDiff_mollifier n).continuous.comp (continuous_const.sub continuous_id)
    have hρs : HasCompactSupport fun y : Plane => (mollifier n (x - y) : ℝ) :=
      (hasCompactSupport_mollifier n).comp_homeomorph (Homeomorph.subLeft x)
    obtain ⟨M, hM⟩ := hρs.exists_bound_of_continuous hρc
    have hint : ∀ f : Plane → ℝ, LocallyIntegrable f →
        Integrable fun y => (mollifier n (x - y) : ℝ) • f y := fun f hf =>
      hf.integrable_smul_left_of_hasCompactSupport hρc hρs
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have hbound : ∀ m, ‖moll n (moll m χ) x - moll n χ x‖ ≤
        M * (eLpNorm (moll m (S.indicator χ) - S.indicator χ) 1 volume).toReal := by
      intro m
      have hsub : MemLp (moll m (S.indicator χ) - S.indicator χ) 1 volume :=
        (memLp_moll le_rfl ENNReal.one_ne_top m hχS).sub hχS
      have hsubi := (memLp_one_iff_integrable.1 hsub)
      have hr1n : r ≤ 1 := hr1 n
      rw [moll_apply, moll_apply, ← integral_sub (hint _ (hsm m).continuous.locallyIntegrable)
        (hint _ hχ), eLpNorm_one_eq_lintegral_eNorm hsubi.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hsubi.aestronglyMeasurable, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hsubi.norm.const_mul M) (Eventually.of_forall fun y => ?_)
      rw [← smul_sub, norm_smul]
      by_cases hy : (mollifier n (x - y) : ℝ) = 0
      · rw [hy, norm_zero, zero_mul]
        exact mul_nonneg ((norm_nonneg _).trans (hM x)) (norm_nonneg _)
      have hy1 : y ∈ ball x 1 := by
        have h1 : x - y ∈ Function.support (mollifier n : Plane → ℝ) := hy
        rw [support_mollifier, mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at h1
        exact mem_ball.2 (h1.trans_le hr1n)
      rw [hmem m y hy1, hmemχ y hy1]
      exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have h1 := tendsto_eLpNorm_moll_sub (le_refl 1) ENNReal.one_ne_top hχS
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa using h2.const_mul M
  have h1 : Tendsto (fun m => ‖moll n (moll m χ) x - moll m χ x‖ₑ) atTop
      (𝓝 ‖moll n χ x - χ x‖ₑ) := (hlim.sub hx).eNorm
  refine le_of_tendsto' h1 fun m => ?_
  exact (gm_morrey_smooth ((hsm m).of_le (by exact_mod_cast le_top)) n x).trans
    (mul_le_mul_right (hD m) _)

end Magnetic
