module

public import css_gwp.Magnetic.Heat.Weight
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The heat kernel on `ℝ²`

Pointwise Gaussian bounds, integrals, `L^p` norms, Chapman–Kolmogorov, joint smoothness and the
heat equation for `heatKernel`, together with the basic facts on the weight `wt`.

The derivative bound `|∂_j G_t| ≤ 2 t^{-1/2} G_{2t}` (`abs_dHeatKernel_le`) reduces every estimate
for derivatives of `e^{tΔ}` to an estimate for `e^{2tΔ}`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Magnetic.Heat

/-! ### The weight -/

theorem wt_pos (ε : ℝ) (x : Plane) : 0 < wt ε x := Real.exp_pos _

theorem contDiff_wt (ε : ℝ) : ContDiff ℝ ∞ (wt ε) := by
  unfold wt
  refine Real.contDiff_exp.comp (contDiff_const.mul ?_)
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity

theorem continuous_wt (ε : ℝ) : Continuous (wt ε) := (contDiff_wt ε).continuous

theorem wt_le_one {ε : ℝ} (hε : 0 ≤ ε) (x : Plane) : wt ε x ≤ 1 := by
  unfold wt
  rw [Real.exp_le_one_iff]
  have := Real.sqrt_nonneg (1 + ‖x‖ ^ 2)
  nlinarith

theorem wt_rpow (ε m : ℝ) (x : Plane) : wt ε x ^ m = wt (ε * m) x := by
  unfold wt
  rw [← Real.exp_mul]
  ring_nf

lemma sqrt_one_add_sq_le {r : ℝ} (hr : 0 ≤ r) : Real.sqrt (1 + r ^ 2) ≤ 1 + r := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

private lemma le_sqrt_one_add_sq {r : ℝ} (_hr : 0 ≤ r) : r ≤ Real.sqrt (1 + r ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  linarith

/-- `wt ε` is integrable for `ε > 0`. -/
theorem integrable_wt {ε : ℝ} (hε : 0 < ε) : Integrable (wt ε) := by
  have hJ : Integrable (fun x : Plane => (1 + ‖x‖) ^ (-(3 : ℝ))) :=
    integrable_one_add_norm (by simp; norm_num)
  set c : ℝ := min 1 (ε / 3) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  refine (hJ.const_mul (c ^ 3)⁻¹).mono' (continuous_wt ε).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hr := norm_nonneg x
  rw [Real.norm_of_nonneg (wt_pos _ _).le]
  have h1 : c * (1 + ‖x‖) ≤ Real.exp (ε / 3 * ‖x‖) := by
    have h2 := Real.add_one_le_exp (ε / 3 * ‖x‖)
    have h3 : c ≤ 1 := min_le_left _ _
    have h4 : c ≤ ε / 3 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h4 hr]
  have h5 : (c * (1 + ‖x‖)) ^ 3 ≤ Real.exp (ε * ‖x‖) := by
    refine (pow_le_pow_left₀ (by positivity) h1 3).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h6 : wt ε x ≤ Real.exp (-(ε * ‖x‖)) := by
    unfold wt
    rw [Real.exp_le_exp]
    nlinarith [le_sqrt_one_add_sq hr]
  refine h6.trans ?_
  rw [Real.exp_neg, Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) h5

/-- `wt ε ∈ L^q` for every `q ≠ 0` when `ε > 0`. -/
theorem memLp_wt {ε : ℝ} (hε : 0 < ε) {q : ℝ≥0∞} (hq0 : q ≠ 0) : MemLp (wt ε) q volume := by
  have htop : MemLp (wt ε) (⊤ : ℝ≥0∞) volume :=
    memLp_top_of_bound (continuous_wt ε).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (wt_pos _ _).le]; exact wt_le_one hε.le x)
  by_cases hqt : q = (⊤ : ℝ≥0∞)
  · subst hqt; exact htop
  rw [← integrable_norm_rpow_iff (continuous_wt ε).aestronglyMeasurable hq0 hqt]
  refine (integrable_wt (mul_pos hε (ENNReal.toReal_pos hq0 hqt))).congr
    (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_of_nonneg (wt_pos _ _).le, wt_rpow]

theorem norm_e_eq (j : Fin 2) : ‖e j‖ = 1 := by simp [e]

/-! ### Elementary properties of the kernel -/

theorem heatKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Plane) : 0 ≤ heatKernel t x := by
  unfold heatKernel
  have := Real.pi_pos
  positivity

theorem heatKernel_neg (t : ℝ) (x : Plane) : heatKernel t (-x) = heatKernel t x := by
  simp [heatKernel]

@[fun_prop]
theorem continuous_heatKernel (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel; fun_prop

@[fun_prop]
theorem measurable_heatKernel_uncurry :
    Measurable (fun q : ℝ × Plane => heatKernel q.1 q.2) := by
  unfold heatKernel; fun_prop

theorem heatKernel_le {t : ℝ} (ht : 0 < t) (x : Plane) : heatKernel t x ≤ t⁻¹ := by
  unfold heatKernel
  have hpi := Real.two_le_pi
  have h1 : Real.exp (-(‖x‖ ^ 2) / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
  calc _ ≤ (4 * Real.pi * t)⁻¹ * 1 := by gcongr
    _ ≤ t⁻¹ := by
        rw [mul_one]
        exact inv_anti₀ ht (by nlinarith)

/-- `∫ G_t = 1`. -/
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x, heatKernel t x = 1 := by
  have hb : (0 : ℝ) < (4 * t)⁻¹ := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) hb
  have h2 : (Module.finrank ℝ Plane : ℝ) / 2 = 1 := by simp
  rw [h2, Real.rpow_one] at h
  have h3 : ∀ x : Plane, heatKernel t x
      = (4 * Real.pi * t)⁻¹ * Real.exp (-(4 * t)⁻¹ * ‖x‖ ^ 2) := by
    intro x; unfold heatKernel; congr 2; field_simp
  simp_rw [h3]
  rw [integral_const_mul, h]
  have := Real.pi_pos
  field_simp

theorem integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t) :=
  Integrable.of_integral_ne_zero (by rw [integral_heatKernel ht]; exact one_ne_zero)

theorem integral_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : Plane) :
    ∫ y, heatKernel t (x - y) = 1 := by
  rw [integral_sub_left_eq_self (heatKernel t) volume x, integral_heatKernel ht]

theorem integrable_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : Plane) :
    Integrable (fun y => heatKernel t (x - y)) :=
  (integrable_heatKernel ht).comp_sub_left x

theorem lintegral_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (heatKernel t x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel ht)
    (Eventually.of_forall (heatKernel_nonneg ht.le)), integral_heatKernel ht, ENNReal.ofReal_one]

theorem lintegral_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (heatKernel t (x - y)) = 1 := by
  rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (heatKernel t y)) x,
    lintegral_heatKernel ht]

theorem lintegral_heatKernel_sub_right {t : ℝ} (ht : 0 < t) (y : Plane) :
    ∫⁻ x, ENNReal.ofReal (heatKernel t (x - y)) = 1 := by
  rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (heatKernel t x)) y,
    lintegral_heatKernel ht]

/-! ### The derivative and Gaussian domination -/

/-- `∂_j G_t(z) = -(z_j / 2t) G_t(z)`. -/
@[expose] noncomputable def dHeatKernel (j : Fin 2) (t : ℝ) (z : Plane) : ℝ :=
  -(z j) / (2 * t) * heatKernel t z

@[fun_prop]
theorem continuous_dHeatKernel (j : Fin 2) (t : ℝ) : Continuous (dHeatKernel j t) := by
  unfold dHeatKernel; fun_prop

@[fun_prop]
theorem measurable_dHeatKernel_uncurry (j : Fin 2) :
    Measurable (fun q : ℝ × Plane => dHeatKernel j q.1 q.2) := by
  unfold dHeatKernel; fun_prop

theorem heatKernel_two_mul (t : ℝ) (z : Plane) :
    heatKernel (2 * t) z = (8 * Real.pi * t)⁻¹ * Real.exp (-(‖z‖ ^ 2) / (8 * t)) := by
  unfold heatKernel; ring_nf

private lemma heatKernel_eq_mul_exp (t : ℝ) (z : Plane) :
    heatKernel t z = 2 * heatKernel (2 * t) z * Real.exp (-(‖z‖ ^ 2) / (8 * t)) := by
  rw [heatKernel_two_mul]
  unfold heatKernel
  have h : Real.exp (-(‖z‖ ^ 2) / (4 * t))
      = Real.exp (-(‖z‖ ^ 2) / (8 * t)) * Real.exp (-(‖z‖ ^ 2) / (8 * t)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h]; ring

private lemma mul_exp_le {t r : ℝ} (ht : 0 < t) :
    r / (2 * t) * Real.exp (-(r ^ 2) / (8 * t)) ≤ (Real.sqrt t)⁻¹ := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set u := r / Real.sqrt t with hu
  have hr : r = u * Real.sqrt t := by rw [hu]; field_simp
  have h1 : -(r ^ 2) / (8 * t) = -(u ^ 2 / 8) := by
    rw [hr, mul_pow, hst]; field_simp
  have h2 : r / (2 * t) = u / 2 * (Real.sqrt t)⁻¹ := by
    rw [hr]; field_simp; rw [hst]
  rw [h1, h2]
  have h3 : u / 2 * Real.exp (-(u ^ 2 / 8)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have := Real.add_one_le_exp (u ^ 2 / 8)
    nlinarith [sq_nonneg (u - 2)]
  calc u / 2 * (Real.sqrt t)⁻¹ * Real.exp (-(u ^ 2 / 8))
      = (u / 2 * Real.exp (-(u ^ 2 / 8))) * (Real.sqrt t)⁻¹ := by ring
    _ ≤ 1 * (Real.sqrt t)⁻¹ := by gcongr
    _ = _ := one_mul _

private lemma norm_div_mul_heatKernel_le {t : ℝ} (ht : 0 < t) (z : Plane) :
    ‖z‖ / (2 * t) * heatKernel t z ≤ 2 * (Real.sqrt t)⁻¹ * heatKernel (2 * t) z := by
  have hG := heatKernel_nonneg (t := 2 * t) (by positivity) z
  rw [heatKernel_eq_mul_exp t z]
  calc ‖z‖ / (2 * t) * (2 * heatKernel (2 * t) z * Real.exp (-(‖z‖ ^ 2) / (8 * t)))
      = 2 * heatKernel (2 * t) z * (‖z‖ / (2 * t) * Real.exp (-(‖z‖ ^ 2) / (8 * t))) := by ring
    _ ≤ 2 * heatKernel (2 * t) z * (Real.sqrt t)⁻¹ := by
        gcongr
        exact mul_exp_le ht
    _ = _ := by ring

/-- **Gaussian domination of the derivative**: `|∂_j G_t| ≤ 2 t^{-1/2} G_{2t}`. -/
theorem abs_dHeatKernel_le {t : ℝ} (ht : 0 < t) (j : Fin 2) (z : Plane) :
    |dHeatKernel j t z| ≤ 2 * (Real.sqrt t)⁻¹ * heatKernel (2 * t) z := by
  refine le_trans ?_ (norm_div_mul_heatKernel_le ht z)
  unfold dHeatKernel
  rw [abs_mul, abs_of_nonneg (heatKernel_nonneg ht.le z), abs_div, abs_neg,
    abs_of_pos (show 0 < 2 * t by positivity)]
  have : |z j| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z j
  have := heatKernel_nonneg ht.le z
  gcongr

theorem integrable_dHeatKernel {t : ℝ} (ht : 0 < t) (j : Fin 2) :
    Integrable (dHeatKernel j t) := by
  refine ((integrable_heatKernel (t := 2 * t) (by positivity)).const_mul
    (2 * (Real.sqrt t)⁻¹)).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  exact abs_dHeatKernel_le ht j z

/-- First moment: `‖x‖ G_t(x) ≤ 4 √t G_{2t}(x)`. -/
theorem norm_mul_heatKernel_le {t : ℝ} (ht : 0 < t) (z : Plane) :
    ‖z‖ * heatKernel t z ≤ 4 * Real.sqrt t * heatKernel (2 * t) z := by
  have h := mul_le_mul_of_nonneg_left (norm_div_mul_heatKernel_le ht z)
    (show 0 ≤ 2 * t by positivity)
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have h1 : 2 * t * (‖z‖ / (2 * t) * heatKernel t z) = ‖z‖ * heatKernel t z := by field_simp
  have h2 : 2 * t * (2 * (Real.sqrt t)⁻¹ * heatKernel (2 * t) z)
      = 4 * Real.sqrt t * heatKernel (2 * t) z := by
    have h3 : t * (Real.sqrt t)⁻¹ = Real.sqrt t := by
      rw [mul_inv_eq_iff_eq_mul₀ hs.ne']; exact hst.symm
    linear_combination (4 * heatKernel (2 * t) z) * h3
  rwa [h1, h2] at h

theorem integrable_norm_mul_heatKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => ‖z‖ * heatKernel t z) := by
  refine ((integrable_heatKernel (t := 2 * t) (by positivity)).const_mul
    (4 * Real.sqrt t)).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (heatKernel_nonneg ht.le z))]
  exact norm_mul_heatKernel_le ht z

theorem integral_norm_mul_heatKernel_le {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖z‖ * heatKernel t z ≤ 4 * Real.sqrt t := by
  have h2 : 0 < 2 * t := by positivity
  refine (integral_mono (integrable_norm_mul_heatKernel ht)
    ((integrable_heatKernel h2).const_mul (4 * Real.sqrt t))
    (norm_mul_heatKernel_le ht)).trans_eq ?_
  rw [integral_const_mul, integral_heatKernel h2, mul_one]

/-! ### `L^p` norms -/

/-- `‖G_t‖_p ≤ t^{-(1 - 1/p)}`, `1 ≤ p ≤ ∞`; with `1/q + 1/p = 1` this is `t^{-1/q}`. -/
theorem eLpNorm_heatKernel_le {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (heatKernel t) p volume ≤ ENNReal.ofReal (t ^ (-(1 - (p⁻¹).toReal))) := by
  have hbound : ∀ x, ‖heatKernel t x‖ ≤ t⁻¹ := fun x => by
    rw [Real.norm_of_nonneg (heatKernel_nonneg ht.le x)]; exact heatKernel_le ht x
  by_cases htop : p = (⊤ : ℝ≥0∞)
  · subst htop
    rw [eLpNorm_exponent_top (continuous_heatKernel t).aestronglyMeasurable]
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, Real.rpow_neg_one]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hbound)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  rw [ENNReal.toReal_inv, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 htop]
  have h1 : ∫⁻ x, ‖heatKernel t x‖ₑ ^ p.toReal ≤ ENNReal.ofReal (t⁻¹ ^ (p.toReal - 1)) := by
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (t⁻¹ ^ (p.toReal - 1)) * ENNReal.ofReal (heatKernel t x) := by
          refine lintegral_mono fun x => ?_
          have h0 := heatKernel_nonneg ht.le x
          rw [Real.eNorm_of_nonneg h0, ENNReal.ofReal_rpow_of_nonneg h0 hr0.le,
            ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h2 : heatKernel t x ^ p.toReal
              = heatKernel t x ^ (p.toReal - 1) * heatKernel t x := by
            conv_lhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
            rw [Real.rpow_add_one' h0 (by simpa using hr0.ne')]
          rw [h2]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow h0 (heatKernel_le ht x) (sub_nonneg.2 hr)) h0
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heatKernel ht, mul_one]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_mul ht.le]
  congr 2
  field_simp
  exact (continuous_heatKernel t).aestronglyMeasurable

/-- `‖∂_j G_t‖_p ≤ 2 t^{-1/2-(1 - 1/p)}`, `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_dHeatKernel_le {t : ℝ} (ht : 0 < t) (j : Fin 2) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (dHeatKernel j t) p volume ≤
      ENNReal.ofReal (2 * t ^ (-(1 / 2) - (1 - (p⁻¹).toReal))) := by
  have h2 : 0 < 2 * t := by positivity
  have hle : eLpNorm (dHeatKernel j t) p volume ≤
      eLpNorm ((2 * (Real.sqrt t)⁻¹) • heatKernel (2 * t)) p volume :=
    eLpNorm_mono_real (by fun_prop) fun z => abs_dHeatKernel_le ht j z
  refine hle.trans ?_
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
  refine (mul_le_mul_right (eLpNorm_heatKernel_le h2 hp) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hα : 0 ≤ 1 - (p⁻¹).toReal := by
    have : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hp
    have := ENNReal.toReal_mono ENNReal.one_ne_top this
    simp only [ENNReal.toReal_one] at this
    linarith
  have h3 : (2 * t) ^ (-(1 - (p⁻¹).toReal)) ≤ t ^ (-(1 - (p⁻¹).toReal)) :=
    Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
  rw [sub_eq_add_neg (-(1 / 2)), Real.rpow_add ht, Real.rpow_neg ht.le (1 / 2),
    ← Real.sqrt_eq_rpow, ← mul_assoc]
  gcongr

/-! ### Chapman–Kolmogorov -/

private lemma heatKernel_mul_heatKernel {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y z : Plane) :
    heatKernel t (x - z) * heatKernel s (z - y)
      = heatKernel (t + s) (x - y)
        * heatKernel (t * s / (t + s)) (z - (t + s)⁻¹ • (s • x + t • y)) := by
  have hts : 0 < t + s := by positivity
  have hpi := Real.pi_pos
  unfold heatKernel
  have hc : (4 * Real.pi * t)⁻¹ * (4 * Real.pi * s)⁻¹
      = (4 * Real.pi * (t + s))⁻¹ * (4 * Real.pi * (t * s / (t + s)))⁻¹ := by field_simp
  have he : -(‖x - z‖ ^ 2) / (4 * t) + -(‖z - y‖ ^ 2) / (4 * s)
      = -(‖x - y‖ ^ 2) / (4 * (t + s))
        + -(‖z - (t + s)⁻¹ • (s • x + t • y)‖ ^ 2) / (4 * (t * s / (t + s))) := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [mul_mul_mul_comm, ← Real.exp_add, he, Real.exp_add, hc, mul_mul_mul_comm]

/-- **Chapman–Kolmogorov**: `∫ G_t(x - z) G_s(z - y) dz = G_{t+s}(x - y)`. -/
theorem integral_heatKernel_mul_heatKernel {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : Plane) :
    ∫ z, heatKernel t (x - z) * heatKernel s (z - y) = heatKernel (t + s) (x - y) := by
  simp_rw [heatKernel_mul_heatKernel ht hs x y]
  rw [integral_const_mul, integral_sub_right_eq_self (heatKernel (t * s / (t + s))),
    integral_heatKernel (by positivity), mul_one]

theorem lintegral_heatKernel_mul_heatKernel {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : Plane) :
    ∫⁻ z, ENNReal.ofReal (heatKernel t (x - z)) * ENNReal.ofReal (heatKernel s (z - y))
      = ENNReal.ofReal (heatKernel (t + s) (x - y)) := by
  have h : ∀ z, ENNReal.ofReal (heatKernel t (x - z)) * ENNReal.ofReal (heatKernel s (z - y))
      = ENNReal.ofReal (heatKernel (t + s) (x - y)) * ENNReal.ofReal
        (heatKernel (t * s / (t + s)) (z - (t + s)⁻¹ • (s • x + t • y))) := fun z => by
    rw [← ENNReal.ofReal_mul (heatKernel_nonneg ht.le _), heatKernel_mul_heatKernel ht hs x y,
      ENNReal.ofReal_mul (heatKernel_nonneg (by positivity) _)]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_heatKernel_sub_right (by positivity), mul_one]

end Magnetic.Heat
