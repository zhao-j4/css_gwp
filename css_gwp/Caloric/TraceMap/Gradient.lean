module

public import css_gwp.Caloric.TraceMap.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Evolution
import css_gwp.Caloric.Energy
import css_gwp.Caloric.ScalarData
import css_gwp.Caloric.ScalarBounds.Charge
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Heat.Strichartz
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.MagneticFieldSmoothing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The covariant gradient difference at positive heat-times

`covD_diff_le` and `covD_diff_log`, with a backward Grönwall inequality and the pointwise bounds
`|F₁₂(r)| ≤ r^{-1/2} ‖F̄‖₂`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Backward Grönwall -/

private lemma lintegral_back_weight {k σ S : ℝ} (hk : 0 ≤ k) (hσ : 0 < σ) (h : σ ≤ S) :
    ∫⁻ r in Ioo σ S, ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ) * Real.exp (4 * k * (√S - √r))) =
      ENNReal.ofReal ((Real.exp (4 * k * (√S - √σ)) - 1) / 2) := by
  set g : ℝ → ℝ := fun r => -(Real.exp (4 * k * (√S - √r)) / 2)
  set g' : ℝ → ℝ := fun r => k * r ^ (-(1 / 2) : ℝ) * Real.exp (4 * k * (√S - √r))
  have hpos : ∀ r ∈ uIcc σ S, 0 < r := fun r hr => by
    rw [uIcc_of_le h] at hr
    exact hσ.trans_le hr.1
  have hderiv : ∀ r ∈ uIcc σ S, HasDerivAt g (g' r) r := by
    intro r hr
    have hr0 := hpos r hr
    have h1 := (((((Real.hasDerivAt_sqrt hr0.ne').const_sub √S).const_mul (4 * k)).exp).div_const
      2).neg
    refine h1.congr_deriv ?_
    simp only [g']
    rw [Real.rpow_neg hr0.le, ← Real.sqrt_eq_rpow]
    have : √r ≠ 0 := (Real.sqrt_pos.2 hr0).ne'
    field_simp
    ring
  have hcont : ContinuousOn g' (uIcc σ S) := by
    refine ((continuousOn_const.mul (continuousOn_id.rpow_const fun r hr =>
      Or.inl (hpos r hr).ne')).mul ?_)
    exact (by fun_prop : Continuous fun r => Real.exp (4 * k * (√S - √r))).continuousOn
  have hint : IntegrableOn g' (Ioo σ S) := by
    rw [uIcc_of_le h] at hcont
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h0 : ∀ r ∈ Ioo σ S, 0 ≤ g' r := fun r hr => by
    have := Real.rpow_nonneg (hσ.trans hr.1).le (-(1 / 2) : ℝ)
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo h0),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [g, sub_self, mul_zero, Real.exp_zero]
  congr 1
  ring

/-- Backward Grönwall inequality with the kernel `k r^{-1/2}`: if `E` is bounded by a finite
constant on `[s, S)` and `E(σ) ≤ a + ∫_σ^S k r^{-1/2} E(r) dr` there, then
`E(σ) ≤ 2 e^{4k S^{1/2}} a`. No measurability of `E` is needed. -/
theorem gronwall_sqrt_backward {s S k : ℝ} (hs : 0 < s) (hk : 0 ≤ k) {a M : ℝ≥0∞} (hM : M ≠ ⊤)
    {E : ℝ → ℝ≥0∞} (hb : ∀ σ ∈ Ico s S, E σ ≤ M)
    (h : ∀ σ ∈ Ico s S, E σ ≤ a + ∫⁻ r in Ioo σ S, ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) * E r) :
    ∀ σ ∈ Ico s S, E σ ≤ ENNReal.ofReal (2 * Real.exp (4 * k * √S)) * a := by
  intro σ hσ
  set w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (4 * k * (√S - √r))) with hw
  set w' : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-(4 * k * (√S - √r)))) with hw'
  have hww : ∀ r, w r * w' r = 1 := fun r => by
    simp only [hw, hw']
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hw'1 : ∀ r ∈ Ico s S, w' r ≤ 1 := fun r hr => by
    simp only [hw']
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (Real.sqrt_le_sqrt hr.2.le))
  set W : ℝ≥0∞ := ⨆ r ∈ Ico s S, w' r * E r with hW
  have hWtop : W ≠ ⊤ := by
    refine ne_top_of_le_ne_top hM (iSup₂_le fun r hr => ?_)
    exact (mul_le_of_le_one_left' (hw'1 r hr)).trans (hb r hr)
  have hEW : ∀ r ∈ Ico s S, E r ≤ w r * W := fun r hr => by
    calc E r = w r * (w' r * E r) := by rw [← mul_assoc, hww, one_mul]
      _ ≤ w r * W := by
        gcongr
        exact le_iSup₂ (f := fun r (_ : r ∈ Ico s S) => w' r * E r) r hr
  have hWa : W ≤ a + W / 2 := by
    refine iSup₂_le fun t ht => ?_
    have ht0 : 0 < t := hs.trans_le ht.1
    have hI : ∫⁻ r in Ioo t S, ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) * E r ≤
        w t * (W / 2) := by
      calc ∫⁻ r in Ioo t S, ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) * E r
          ≤ ∫⁻ r in Ioo t S,
              ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ) * Real.exp (4 * k * (√S - √r))) * W := by
            refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
            have h0 : 0 ≤ k * r ^ (-(1 / 2) : ℝ) :=
              mul_nonneg hk (Real.rpow_nonneg (ht0.trans hr.1).le _)
            rw [ENNReal.ofReal_mul h0, mul_assoc]
            gcongr
            exact hEW r ⟨ht.1.trans hr.1.le, hr.2⟩
        _ = ENNReal.ofReal ((Real.exp (4 * k * (√S - √t)) - 1) / 2) * W := by
            rw [lintegral_mul_const' _ _ hWtop, lintegral_back_weight hk ht0 ht.2.le]
        _ ≤ ENNReal.ofReal (Real.exp (4 * k * (√S - √t)) / 2) * W := by
            gcongr
            linarith
        _ = w t * (W / 2) := by
            rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, hw]
            simp only [div_eq_mul_inv]
            ring
    calc w' t * E t ≤ w' t * (a + w t * (W / 2)) := by
          gcongr
          exact (h t ht).trans (add_le_add le_rfl hI)
      _ = w' t * a + W / 2 := by
          rw [mul_add, ← mul_assoc, mul_comm (w' t) (w t), hww, one_mul]
      _ ≤ a + W / 2 := by
          gcongr
          exact mul_le_of_le_one_left' (hw'1 t ht)
  have hW2 : W ≤ 2 * a := by
    have hhalf : W / 2 ≠ ⊤ := ENNReal.div_ne_top hWtop two_ne_zero
    have h1 : W / 2 + W / 2 ≤ a + W / 2 := by rwa [ENNReal.add_halves]
    have h2 : W / 2 ≤ a := (ENNReal.add_le_add_iff_right hhalf).1 h1
    calc W = W / 2 + W / 2 := (ENNReal.add_halves W).symm
      _ ≤ a + a := add_le_add h2 h2
      _ = 2 * a := (two_mul a).symm
  have hwS : w σ ≤ ENNReal.ofReal (Real.exp (4 * k * √S)) := by
    simp only [hw]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) (by positivity)
  calc E σ ≤ w σ * W := hEW σ hσ
    _ ≤ ENNReal.ofReal (Real.exp (4 * k * √S)) * (2 * a) := mul_le_mul' hwS hW2
    _ = ENNReal.ofReal (2 * Real.exp (4 * k * √S)) * a := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

/-! ### The covariant gradient -/

/-- `‖F₁₂(r)‖_∞`, for the difference of two flows: `|δF(r, x)| ≤ r^{-1/2} ‖δF̄‖₂`. -/
theorem enorm_magField_sub_le {T : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') {r : ℝ} (hr : r ∈ Ioo 0 T)
    (x : Plane) :
    ‖magField A (r, x) - magField A' (r, x)‖ₑ ≤
      ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * eLpNorm (fun y => X.F y - X'.F y) 2 volume := by
  have hF := X.memLp_F
  have hF' := X'.memLp_F
  have hsub : MemLp (X.F - X'.F) 2 volume := hF.sub hF'
  have he : ∀ y : Plane, magField A (r, y) - magField A' (r, y) = heat r (X.F - X'.F) y := by
    intro y
    rw [magField_eq_heat h.ym h.mag hF hr, magField_eq_heat h'.ym h'.mag hF' hr,
      Heat.heat_sub (Heat.heatAdm_of_memLp one_le_two hF) (Heat.heatAdm_of_memLp one_le_two hF')
        hr.1]
  have hc : Continuous fun y : Plane => magField A (r, y) - magField A' (r, y) :=
    (continuous_slice_of_continuousOn_slab
      (contDiffOn_magField (isOpen_slab T) h.ym.smooth).continuousOn hr).sub
      (continuous_slice_of_continuousOn_slab
        (contDiffOn_magField (isOpen_slab T) h'.ym.smooth).continuousOn hr)
  refine (eNorm_le_eLpNorm_top_of_continuous hc x).trans ?_
  rw [funext he]
  refine (Heat.eLpNorm_heat_le hsub.aestronglyMeasurable hr.1 one_le_two le_top).trans_eq ?_
  norm_num
  rfl

/-- `|F₁₂(r, x)| ≤ r^{-1/2} ‖F̄‖₂`. -/
theorem enorm_magField_le {T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) {r : ℝ} (hr : r ∈ Ioo 0 T) (x : Plane) :
    ‖magField A (r, x)‖ₑ ≤ ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * eLpNorm X.F 2 volume := by
  have hF := X.memLp_F
  have hc : Continuous fun y : Plane => magField A (r, y) :=
    continuous_slice_of_continuousOn_slab
      (contDiffOn_magField (isOpen_slab T) h.ym.smooth).continuousOn hr
  refine (eNorm_le_eLpNorm_top_of_continuous hc x).trans ?_
  rw [funext (magField_eq_heat h.ym h.mag hF hr)]
  refine (Heat.eLpNorm_heat_le hF.aestronglyMeasurable hr.1 one_le_two le_top).trans_eq ?_
  norm_num

private lemma sum_curv_covD (A : HConn) (φ : HPlane → ℂ) (z : HPlane) (j : Fin 2) :
    ‖∑ l, (curv A (ex j) (ex l) z : ℂ) * covD A (ex l) φ z‖ =
        ‖(magField A z : ℂ) * covD A (ex (1 - j)) φ z‖ ∧
      (∑ l, (curv A (ex j) (ex l) z : ℂ) * covD A (ex l) φ z) =
        (if j = 0 then 1 else -1) * ((magField A z : ℂ) * covD A (ex (1 - j)) φ z) := by
  have h2 : (∑ l, (curv A (ex j) (ex l) z : ℂ) * covD A (ex l) φ z) =
      (if j = 0 then 1 else -1) * ((magField A z : ℂ) * covD A (ex (1 - j)) φ z) := by
    have h10 : curv A (ex 1) (ex 0) z = -curv A (ex 0) (ex 1) z := by
      rw [curv_antisymm A (ex 1) (ex 0)]
    have h0 : ∀ i, curv A (ex i) (ex i) z = 0 := fun i => by simp [curv]
    rw [Fin.sum_univ_two]
    fin_cases j <;> simp [magField, h10, h0]
  refine ⟨?_, h2⟩
  rw [h2, norm_mul]
  split_ifs <;> simp

/-- `‖2i δ(F_j^ℓ 𝐃_ℓφ)‖₂ ≤ 2 r^{-1/2} (‖F̄‖₂ ‖δ𝐃φ‖₂ + ‖δF̄‖₂ ‖𝐃'φ'‖₂)`, summed over `j`. -/
private lemma sum_eLpNorm_source_le {T : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') {r : ℝ} (hr : r ∈ Ioo 0 T) :
    ∑ j, eLpNorm (fun x : Plane =>
        2 * Complex.I * (∑ l, (curv A (ex j) (ex l) (r, x) : ℂ) * covD A (ex l) φ (r, x)) -
        2 * Complex.I * (∑ l, (curv A' (ex j) (ex l) (r, x) : ℂ) * covD A' (ex l) φ' (r, x)))
          2 volume ≤
      2 * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
        (eLpNorm X.F 2 volume * (∑ j, eLpNorm (fun x : Plane =>
            covD A (ex j) φ (r, x) - covD A' (ex j) φ' (r, x)) 2 volume) +
          eLpNorm (fun y => X.F y - X'.F y) 2 volume *
            ∑ j, eLpNorm (fun x : Plane => covD A' (ex j) φ' (r, x)) 2 volume) := by
  set c := ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) with hc
  set F := eLpNorm X.F 2 volume with hF
  set dF := eLpNorm (fun y => X.F y - X'.F y) 2 volume with hdF
  set V : Fin 2 → Plane → ℂ := fun l x => covD A (ex l) φ (r, x) - covD A' (ex l) φ' (r, x) with hV
  set U' : Fin 2 → Plane → ℂ := fun l x => covD A' (ex l) φ' (r, x) with hU'
  have hU'c : ∀ l, Continuous (U' l) := fun l =>
    continuous_slice_of_continuousOn_slab (contDiffOn_covD_of_flow h' (ex l)).continuousOn hr
  have hVc : ∀ l, Continuous (V l) := fun l =>
    (continuous_slice_of_continuousOn_slab (contDiffOn_covD_of_flow h (ex l)).continuousOn hr).sub
      (hU'c l)
  have key : ∀ j : Fin 2, eLpNorm (fun x : Plane =>
      2 * Complex.I * (∑ l, (curv A (ex j) (ex l) (r, x) : ℂ) * covD A (ex l) φ (r, x)) -
      2 * Complex.I * (∑ l, (curv A' (ex j) (ex l) (r, x) : ℂ) * covD A' (ex l) φ' (r, x)))
        2 volume ≤ 2 * c * (F * eLpNorm (V (1 - j)) 2 volume +
          dF * eLpNorm (U' (1 - j)) 2 volume) := by
    intro j
    set l := 1 - j with hl
    refine (eLpNorm_mono_ae
      (g := fun x => ((2 * c.toReal * F.toReal : ℝ)) • ‖V l x‖ +
        (2 * c.toReal * dF.toReal : ℝ) • ‖U' l x‖) (p := 2) ?_
      (Eventually.of_forall fun x => ?_)).trans ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.sub (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
        (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
      · exact (Complex.continuous_ofReal.comp (continuous_slice_of_continuousOn_slab
          (contDiffOn_curv (isOpen_slab T) h.ym.smooth _ _).continuousOn hr)).mul
          (continuous_slice_of_continuousOn_slab (contDiffOn_covD_of_flow h (ex i)).continuousOn hr)
      · exact (Complex.continuous_ofReal.comp (continuous_slice_of_continuousOn_slab
          (contDiffOn_curv (isOpen_slab T) h'.ym.smooth _ _).continuousOn hr)).mul (hU'c i)
    · have hFt : F ≠ ⊤ := X.memLp_F.eLpNorm_ne_top
      have hdFt : dF ≠ ⊤ := (X.memLp_F.sub X'.memLp_F).eLpNorm_ne_top
      have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
      have hb : ‖magField A (r, x)‖ ≤ c.toReal * F.toReal := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top hct hFt) (enorm_magField_le h hr x)
        rwa [toReal_eNorm, ENNReal.toReal_mul] at this
      have hdb : ‖magField A (r, x) - magField A' (r, x)‖ ≤ c.toReal * dF.toReal := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top hct hdFt)
          (enorm_magField_sub_le h h' hr x)
        rwa [toReal_eNorm, ENNReal.toReal_mul] at this
      have h2 : ‖2 * Complex.I‖ = 2 := by simp
      have hsgn : ‖(if j = 0 then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
      rw [← mul_sub, (sum_curv_covD A φ (r, x) j).2, (sum_curv_covD A' φ' (r, x) j).2, ← mul_sub,
        norm_mul, h2, norm_mul, hsgn, one_mul]
      have he : (magField A (r, x) : ℂ) * covD A (ex l) φ (r, x) -
          (magField A' (r, x) : ℂ) * covD A' (ex l) φ' (r, x) =
          (magField A (r, x) : ℂ) * V l x +
            ((magField A (r, x) - magField A' (r, x) : ℝ) : ℂ) * U' l x := by
        simp only [hV, hU', Complex.ofReal_sub]
        ring
      rw [he]
      refine le_trans ?_ (le_abs_self _)
      have := (norm_add_le ((magField A (r, x) : ℂ) * V l x)
        (((magField A (r, x) - magField A' (r, x) : ℝ) : ℂ) * U' l x))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real] at this
      have h3 := mul_le_mul_of_nonneg_right hb (norm_nonneg (V l x))
      have h4 := mul_le_mul_of_nonneg_right hdb (norm_nonneg (U' l x))
      simp only [smul_eq_mul]
      linarith
    · have hFt : F ≠ ⊤ := X.memLp_F.eLpNorm_ne_top
      have hdFt : dF ≠ ⊤ := (X.memLp_F.sub X'.memLp_F).eLpNorm_ne_top
      have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
      have hsm : ∀ (a : ℝ), 0 ≤ a → ∀ f : Plane → ℂ, Continuous f →
          eLpNorm (fun x => a • ‖f x‖) 2 volume ≤ ENNReal.ofReal a * eLpNorm f 2 volume := by
        intro a ha f hf
        refine le_of_eq ?_
        rw [show (fun x => a • ‖f x‖) = a • fun x => ‖f x‖ from rfl, eLpNorm_const_smul,
          Real.eNorm_of_nonneg ha, eLpNorm_norm _ hf.aestronglyMeasurable]
      refine (eLpNorm_add_le (by norm_num)).trans ?_
      refine (add_le_add (hsm _ (by positivity) (V l) (hVc l)) (hsm _ (by positivity) (U' l) (hU'c l))).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal hct, ENNReal.ofReal_toReal hFt, ENNReal.ofReal_toReal hdFt,
        ENNReal.ofReal_ofNat]
      ring
  refine (Finset.sum_le_sum fun j _ => key j).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl]
  ring

/-- Covariant gradient difference at positive heat-times, with the supremum over the lower limit of
the integral. -/
theorem covD_diff_le : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X X' : FEConfig) (A A' : HConn)
    (φ φ' : HPlane → ℂ) (s : ℝ), 0 < lam → IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' →
    s ∈ Ioc 0 S →
    jetDiff A A' 1 2 φ φ' s ≤
      C * (jetDiff A A' 1 2 φ φ' S +
        (⨆ σ ∈ Ico s S, ∑ j, eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
          (covLap A ex (covD A (ex j) φ) (r, x) - covLap A' ex (covD A' (ex j) φ') (r, x)))
            2 volume) +
        eLpNorm (fun x => X.F x - X'.F x) 2 volume) := by
  obtain ⟨C1, hC1⟩ := covD_slice_le 2 le_rfl
  set K : ℝ≥0 := Real.toNNReal (2 * Real.exp 8) with hK
  have hK1 : 1 ≤ K := by
    rw [hK, Real.one_le_toNNReal]
    nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 8 by norm_num)]
  refine ⟨K * (16 * C1 + 1), fun lam S X X' A A' φ φ' s hlam hX hX' hs => ?_⟩
  obtain ⟨hS, -, hF, -, -⟩ := IsSmoothExt.basic hlam hX
  obtain ⟨-, -, hF', hD', -⟩ := IsSmoothExt.basic hlam hX'
  obtain ⟨T1, hT1, f1⟩ := hX.flow
  obtain ⟨T2, hT2, f2⟩ := hX'.flow
  set T := min T1 T2 with hTdef
  have hST : S < T := lt_min hT1 hT2
  have h := f1.mono (min_le_left T1 T2)
  have h' := f2.mono (min_le_right T1 T2)
  set dF := eLpNorm (fun x => X.F x - X'.F x) 2 volume with hdF
  set I : ℝ≥0∞ := ⨆ σ ∈ Ico s S, ∑ j, eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
    (covLap A ex (covD A (ex j) φ) (r, x) - covLap A' ex (covD A' (ex j) φ') (r, x)))
      2 volume with hI
  set E : ℝ → ℝ≥0∞ := fun r => ∑ j, eLpNorm (fun x : Plane =>
    covD A (ex j) φ (r, x) - covD A' (ex j) φ' (r, x)) 2 volume with hE
  have hjet : ∀ r, jetDiff A A' 1 2 φ φ' r = E r := fun r => jetDiff_one A A' 2 φ φ' r
  rw [hjet, hjet]
  set a : ℝ≥0∞ := E S + I + (16 * C1 : ℝ≥0) * dF with ha
  have hfinal : (K : ℝ≥0∞) * a ≤ (K * (16 * C1 + 1) : ℝ≥0) * (E S + I + dF) := by
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    rw [ha]
    have h1 : (1 : ℝ≥0∞) ≤ ((16 * C1 + 1 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast le_add_self
    have h2 : ((16 * C1 : ℝ≥0) : ℝ≥0∞) ≤ ((16 * C1 + 1 : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast le_self_add
    conv_rhs => rw [mul_add]
    gcongr
    exact le_mul_of_one_le_left' h1
  refine le_trans ?_ hfinal
  rcases hs.2.eq_or_lt with rfl | hsS
  · refine le_trans ?_ (le_mul_of_one_le_left' (by exact_mod_cast hK1))
    exact le_self_add.trans le_self_add
  -- finiteness
  have hD'S : ∀ r ∈ Ioo 0 S, ∑ j, eLpNorm (fun x : Plane => covD A' (ex j) φ' (r, x)) 2 volume ≤
      ENNReal.ofReal (4 * C1 * S ^ (-(1 / 2) : ℝ)) := by
    intro r hr
    have h1 : ∀ j, eLpNorm (fun x : Plane => covD A' (ex j) φ' (r, x)) 2 volume ≤
        C1 * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) := by
      intro j
      refine (hC1 S X' A' φ' hS (h'.mono hST.le) hF' r hr j).trans ?_
      have h0 : r ^ (-(-((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2)) = 1 := by norm_num
      rw [h0, ENNReal.ofReal_one, one_mul]
      gcongr
    refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C1.coe_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hDS : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ r ∈ Ioo 0 S,
      ∑ j, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 2 volume ≤ M := by
    obtain ⟨M, hM, hb⟩ := h.bound_Dφ
    refine ⟨∑ _j : Fin 2, M, ENNReal.sum_ne_top.2 fun _ _ => hM, fun r hr =>
      Finset.sum_le_sum fun j _ => hb r ⟨hr.1, hr.2.trans hST⟩ j⟩
  obtain ⟨M, hM, hMb⟩ := hDS
  -- the integral inequality
  set k : ℝ := 2 * S ^ (-(1 / 2) : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  have hkS : k * √S = 2 := by
    rw [hk, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hS]
    norm_num
  have hbound : ∀ σ ∈ Ico s S, E σ ≤ M + ENNReal.ofReal (4 * C1 * S ^ (-(1 / 2) : ℝ)) := by
    intro σ hσ
    have hσS : σ ∈ Ioo 0 S := ⟨hs.1.trans_le hσ.1, hσ.2⟩
    refine le_trans (Finset.sum_le_sum fun j _ => eLpNorm_sub_le one_le_two) ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (hMb σ hσS) (hD'S σ hσS)
  have hineq : ∀ σ ∈ Ico s S, E σ ≤
      a + ∫⁻ r in Ioo σ S, ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) * E r := by
    intro σ hσ
    have hσ0 : 0 < σ := hs.1.trans_le hσ.1
    have hσS : σ ≤ S := hσ.2.le
    have hmemT : ∀ r ∈ uIcc σ S, r ∈ Ioo 0 T := fun r hr => by
      rw [uIcc_of_le hσS] at hr
      exact ⟨hσ0.trans_le hr.1, hr.2.trans_lt hST⟩
    have hsub : Ioo σ S ⊆ Ioo 0 T := Ioo_subset_Ioo hσ0.le hST.le
    have hcov : ∀ j, ContinuousOn (fun z => covLap A ex (covD A (ex j) φ) z -
        covLap A' ex (covD A' (ex j) φ') z) (slab T) := fun j =>
      (contDiffOn_covLap (isOpen_slab T) h.ym.smooth (contDiffOn_covD_of_flow h _) ex).continuousOn.sub
        (contDiffOn_covLap (isOpen_slab T) h'.ym.smooth
          (contDiffOn_covD_of_flow h' _) ex).continuousOn
    set N : Fin 2 → HPlane → ℂ := fun j z =>
      2 * Complex.I * (∑ l, (curv A (ex j) (ex l) z : ℂ) * covD A (ex l) φ z) -
      2 * Complex.I * (∑ l, (curv A' (ex j) (ex l) z : ℂ) * covD A' (ex l) φ' z) with hNdef
    have hN : ∀ j, ContinuousOn (N j) (slab T) := by
      intro j
      refine ContinuousOn.sub (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_))
        (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_))
      · exact (Complex.continuous_ofReal.comp_continuousOn
          (contDiffOn_curv (isOpen_slab T) h.ym.smooth _ _).continuousOn).mul
          (contDiffOn_covD_of_flow h (ex i)).continuousOn
      · exact (Complex.continuous_ofReal.comp_continuousOn
          (contDiffOn_curv (isOpen_slab T) h'.ym.smooth _ _).continuousOn).mul
          (contDiffOn_covD_of_flow h' (ex i)).continuousOn
    have hterm : ∀ j, eLpNorm (fun x : Plane =>
        covD A (ex j) φ (σ, x) - covD A' (ex j) φ' (σ, x)) 2 volume ≤
        eLpNorm (fun x : Plane => covD A (ex j) φ (S, x) - covD A' (ex j) φ' (S, x)) 2 volume +
          eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
            (covLap A ex (covD A (ex j) φ) (r, x) - covLap A' ex (covD A' (ex j) φ') (r, x)))
              2 volume +
          ∫⁻ r in Ioo σ S, eLpNorm (fun x : Plane => N j (r, x)) 2 volume := by
      intro j
      set V : HPlane → ℂ := fun z => covD A (ex j) φ z - covD A' (ex j) φ' z with hVdef
      have hV : ContinuousOn V (slab T) :=
        (contDiffOn_covD_of_flow h _).continuousOn.sub (contDiffOn_covD_of_flow h' _).continuousOn
      set Z : Plane → ℂ := fun x => ∫ r in σ..S, N j (r, x) with hZ
      set L : Plane → ℂ := fun x => ∫ r in σ..S, (covLap A ex (covD A (ex j) φ) (r, x) -
        covLap A' ex (covD A' (ex j) φ') (r, x)) with hL
      have hLc : Continuous L := continuous_intervalIntegral_slab (hcov j) hσ0 hσS hST
      have hZc : Continuous Z := continuous_intervalIntegral_slab (hN j) hσ0 hσS hST
      have hVs : ∀ t ∈ Ioo 0 T, Continuous fun x : Plane => V (t, x) := fun t ht =>
        continuous_slice_of_continuousOn_slab hV ht
      have hftc : (fun x => V (σ, x)) = (fun x => V (S, x)) - L + Z := by
        funext x
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := σ) (b := S)
          (f := fun r => V (r, x)) (f' := fun r => (covLap A ex (covD A (ex j) φ) (r, x) -
            covLap A' ex (covD A' (ex j) φ') (r, x)) - N j (r, x))
          (fun r hr => by
            refine ((h.hasDerivAt_covD (hmemT r hr) x j).sub
              (h'.hasDerivAt_covD (hmemT r hr) x j)).congr_deriv ?_
            simp only [hNdef]
            ring)
          (((continuousOn_line_slab (hcov j) hσ0 hσS hST).sub
            (continuousOn_line_slab (hN j) hσ0 hσS hST)).intervalIntegrable)
        rw [intervalIntegral.integral_sub (continuousOn_line_slab (hcov j) hσ0 hσS hST).intervalIntegrable
          (continuousOn_line_slab (hN j) hσ0 hσS hST).intervalIntegrable] at h1
        simp only [Pi.add_apply, Pi.sub_apply, hL, hZ]
        linear_combination h1
      have hLeq : (fun x : Plane => ∫ r in Ioo σ S, (covLap A ex (covD A (ex j) φ) (r, x) -
          covLap A' ex (covD A' (ex j) φ') (r, x))) = L := by
        funext x
        simp only [hL, intervalIntegral.integral_of_le hσS, integral_Ioc_eq_integral_Ioo]
      have hZle : eLpNorm Z 2 volume ≤
          ∫⁻ r in Ioo σ S, eLpNorm (fun x : Plane => N j (r, x)) 2 volume :=
        eLpNorm_two_le_lintegral_slices (hN j) hσ0.le hST.le hZc
          fun x => eNorm_intervalIntegral_le_lintegral hσS _
      change eLpNorm (fun x => V (σ, x)) 2 volume ≤ eLpNorm (fun x => V (S, x)) 2 volume + _ + _
      rw [hftc, hLeq]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ hZle)
      exact eLpNorm_sub_le one_le_two
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← lintegral_finsetSum'] at hsum
    swap
    · exact fun j _ => (aemeasurable_sliceNorm (hN j) 2).mono_set hsub
    have hIσ : ∑ j, eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
        (covLap A ex (covD A (ex j) φ) (r, x) - covLap A' ex (covD A' (ex j) φ') (r, x)))
          2 volume ≤ I :=
      le_iSup₂ (f := fun σ (_ : σ ∈ Ico s S) => ∑ j, eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
        (covLap A ex (covD A (ex j) φ) (r, x) - covLap A' ex (covD A' (ex j) φ') (r, x)))
          2 volume) σ hσ
    have hsource : ∫⁻ r in Ioo σ S, ∑ j, eLpNorm (fun x : Plane => N j (r, x)) 2 volume ≤
        (16 * C1 : ℝ≥0) * dF +
          ∫⁻ r in Ioo σ S, ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) * E r := by
      set c : ℝ := 8 * C1 * S ^ (-(1 / 2) : ℝ) with hc
      have hc0 : 0 ≤ c := by positivity
      have hpt : ∀ r ∈ Ioo σ S, ∑ j, eLpNorm (fun x : Plane => N j (r, x)) 2 volume ≤
          (ENNReal.ofReal c * dF) * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) +
            ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) * E r := by
        intro r hr
        have hr0 : 0 < r := hσ0.trans hr.1
        have hrS : r ∈ Ioo 0 S := ⟨hr0, hr.2⟩
        refine (sum_eLpNorm_source_le h h' (hsub hr)).trans ?_
        refine (mul_le_mul_right (add_le_add (mul_le_mul_left hF _)
          (mul_le_mul_right (hD'S r hrS) _)) _).trans (le_of_eq ?_)
        rw [hk, hc, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * S ^ (-(1 / 2) : ℝ)),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 * C1),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * C1),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
        simp only [← hdF, hE]
        ring
      refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
      have hm : Measurable fun r : ℝ => (ENNReal.ofReal c * dF) *
          ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by fun_prop
      rw [lintegral_add_left hm]
      gcongr
      rw [lintegral_const_mul _ (by fun_prop)]
      have h1 : ∫⁻ r in Ioo σ S, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) ≤
          ENNReal.ofReal (2 * S ^ (1 / 2 : ℝ)) := by
        refine (lintegral_mono_set (Ioo_subset_Ioo hσ0.le le_rfl)).trans_eq ?_
        rw [lintegral_Ioo_rpow_neg hS.le (by norm_num)]
        congr 1
        norm_num
        ring
      refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
      rw [mul_right_comm, ← ENNReal.ofReal_mul hc0]
      have h2 : c * (2 * S ^ (1 / 2 : ℝ)) = ((16 * C1 : ℝ≥0) : ℝ) := by
        have h3 : S ^ (-(1 / 2) : ℝ) * S ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hS]
          norm_num
        push_cast
        rw [hc]
        linear_combination (16 * (C1 : ℝ)) * h3
      rw [h2, ENNReal.ofReal_coe_nnreal]
    refine hsum.trans ?_
    refine (add_le_add (add_le_add le_rfl hIσ) hsource).trans_eq ?_
    rw [ha, ← add_assoc]
  have hgr := gronwall_sqrt_backward hs.1 hk0 (ENNReal.add_ne_top.2 ⟨hM, ENNReal.ofReal_ne_top⟩)
    hbound hineq s ⟨le_rfl, hsS⟩
  refine hgr.trans (le_of_eq ?_)
  have h8 : 4 * k * √S = 8 := by rw [mul_assoc, hkS]; norm_num
  rw [h8]
  rfl

/-- Covariant gradient difference at positive heat-times, with a logarithm. -/
theorem covD_diff_log : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X X' : FEConfig) (A A' : HConn)
    (φ φ' : HPlane → ℂ) (s : ℝ), 0 < lam → IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' →
    s ∈ Ioc 0 S →
    jetDiff A A' 1 2 φ φ' s ≤
      C * (jetDiff A A' 1 2 φ φ' S +
        ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)) *
          scaleNorm (Ioo s S) 2 (parNormDiff A A' (-(1 / 2)) 3 2 φ φ') +
        eLpNorm (fun x => X.F x - X'.F x) 2 volume) := by
  obtain ⟨C, hC⟩ := covD_diff_le
  refine ⟨C, fun lam S X X' A A' φ φ' s hlam hX hX' hs => ?_⟩
  refine (hC lam S X X' A A' φ φ' s hlam hX hX' hs).trans ?_
  gcongr
  obtain ⟨T1, hT1, f1⟩ := hX.flow
  obtain ⟨T2, hT2, f2⟩ := hX'.flow
  set T := min T1 T2 with hTdef
  have hST : S < T := lt_min hT1 hT2
  have h := f1.mono (min_le_left T1 T2)
  have h' := f2.mono (min_le_right T1 T2)
  refine iSup₂_le fun σ hσ => ?_
  have hσ0 : 0 < σ := hs.1.trans_le hσ.1
  have hsub : Ioo σ S ⊆ Ioo 0 T := Ioo_subset_Ioo hσ0.le hST.le
  set W : Fin 2 → HPlane → ℂ := fun j z => covLap A ex (covD A (ex j) φ) z -
    covLap A' ex (covD A' (ex j) φ') z with hWdef
  have hW : ∀ j, ContinuousOn (W j) (slab T) := fun j =>
    (contDiffOn_covLap (isOpen_slab T) h.ym.smooth (contDiffOn_covD_of_flow h _) ex).continuousOn.sub
      (contDiffOn_covLap (isOpen_slab T) h'.ym.smooth (contDiffOn_covD_of_flow h' _) ex).continuousOn
  have hmink : ∀ j, eLpNorm (fun x : Plane => ∫ r in Ioo σ S, W j (r, x)) 2 volume ≤
      ∫⁻ r in Ioo σ S, eLpNorm (fun x : Plane => W j (r, x)) 2 volume := by
    intro j
    have hc : Continuous fun x : Plane => ∫ r in Ioo σ S, W j (r, x) := by
      refine (continuous_intervalIntegral_slab (hW j) hσ0 hσ.2.le hST).congr fun x => ?_
      rw [intervalIntegral.integral_of_le hσ.2.le, integral_Ioc_eq_integral_Ioo]
    exact eLpNorm_two_le_lintegral_slices (hW j) hσ0.le hST.le hc
      fun x => eNorm_integral_le_lintegral_eNorm _
  refine (Finset.sum_le_sum fun j _ => hmink j).trans ?_
  rw [← lintegral_finsetSum' _ fun j _ => (aemeasurable_sliceNorm (hW j) 2).mono_set hsub]
  have hN : AEMeasurable (parNormDiff A A' (-(1 / 2)) 3 2 φ φ') (volume.restrict (Ioo σ S)) :=
    (aemeasurable_parNormDiff h.ym.smooth h'.ym.smooth h.smooth h'.smooth _ _ _).mono_set hsub
  have hcs : ∫⁻ r in Ioo σ S, ∑ j, eLpNorm (fun x : Plane => W j (r, x)) 2 volume ≤
      scaleNorm (Ioo σ S) 2 (fun _ => 1) *
        scaleNorm (Ioo σ S) 2 (parNormDiff A A' (-(1 / 2)) 3 2 φ φ') := by
    refine lintegral_mul_inv_le measurableSet_Ioo aemeasurable_const hN fun r hr => ?_
    refine (sum_eLpNorm_covLap_covD_sub_le A A' φ φ' r).trans (le_of_eq ?_)
    have hr0 : 0 < r := hσ0.trans hr.1
    have h1 : r ^ (-(1 / 2) + ((3 : ℕ) : ℝ) / 2 : ℝ) = r := by norm_num
    unfold parNormDiff
    rw [h1, one_mul, mul_right_comm, ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne',
      ENNReal.ofReal_one, one_mul]
  refine hcs.trans ?_
  rw [scaleNorm_two_one hσ0 hσ.2.le]
  have hS0 : 0 < S := hs.1.trans_le hs.2
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
    (scaleNorm_mono_set (Ioo_subset_Ioo hσ.1 le_rfl) _ _)
  refine Real.rpow_le_rpow (Real.log_nonneg ((one_le_div hσ0).2 hσ.2.le)) ?_ (by norm_num)
  exact Real.log_le_log (div_pos hS0 hσ0) (div_le_div_of_nonneg_left hS0.le hs.1 hσ.1)

end Magnetic
