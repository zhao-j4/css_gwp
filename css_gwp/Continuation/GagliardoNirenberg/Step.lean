module

public import css_gwp.Magnetic.Defs
public import css_gwp.Picard.Defs
import css_gwp.Magnetic.Analysis.MagneticJet.Tools
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The interpolation step for the Gagliardo–Nirenberg inequality with an `L^∞` endpoint

For `u = ∂_k g` and `v = ∂_k u` one integrates `|u|^p = u ψ(u)`, `ψ(t) = |t|^{p-2} t`, by parts and
applies Hölder's inequality.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The derivative of `t ↦ |t|^{s} t` for `s > 0`. -/
theorem hasDerivAt_abs_rpow_mul_self {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t| ^ s * t) ((s + 1) * |x| ^ s) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [abs_zero, Real.zero_rpow hs.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ => |t| ^ s) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => |t| ^ s := continuous_abs.rpow_const fun _ => Or.inr hs.le
      have h0 := this.tendsto 0
      rw [abs_zero, Real.zero_rpow hs.ne'] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [zero_add, mul_zero, sub_zero, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ ht0, mul_one]
  · have hax : |x| ≠ 0 := abs_ne_zero.2 hx
    have h := ((hasDerivAt_abs hx).rpow_const (p := s) (Or.inl hax)).mul (hasDerivAt_id x)
    refine h.congr_deriv ?_
    have e : |x| ^ s = |x| ^ (s - 1) * |x| := by
      conv_lhs => rw [show s = s - 1 + 1 by ring, Real.rpow_add_one hax]
    have hsg : (SignType.sign x : ℝ) * x = |x| := sign_mul_self x
    simp only [id_eq, mul_one]
    linear_combination (s * |x| ^ (s - 1)) * hsg - s * e

/-- An `L²` function which is bounded belongs to `L^p` for every `p ≥ 2`. -/
theorem memLp_of_memLp_two_of_top {f : Plane → ℝ} (h2 : MemLp f 2 volume) (ht : MemLp f ⊤ volume)
    {p : ℝ≥0∞} (hp : 2 ≤ p) : MemLp f p volume := by
  set F : Plane → ℂ := fun x => (f x : ℂ) with hF
  have hFm : AEStronglyMeasurable F volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable h2.aestronglyMeasurable
  have hn : ∀ q, eLpNorm F q volume = eLpNorm f q volume := fun q =>
    eLpNorm_congr_norm_ae hFm h2.aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_real _)
  have h := eLpNorm_le_two_top hFm hp
  rw [hn, hn, hn] at h
  have hθ : 2 * (p⁻¹).toReal ≤ 1 := by
    have h1 : p⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.2 hp
    have h3 := ENNReal.toReal_mono (by simp) h1
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h3
    rw [ENNReal.toReal_inv]
    linarith
  refine (memLp_iff_eLpNorm_of_ne_zero (lt_of_lt_of_le two_pos hp).ne').2
    (h.trans_lt (ENNReal.mul_lt_top ?_ ?_))
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h2.eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by linarith) ht.eLpNorm_ne_top

/-- Integration by parts: `∫ |∂g|^p ≤ (p - 1) ∫ |g| |∂g|^{p-2} |∂²g|` for `p > 2`. -/
theorem lintegral_rpow_le_of_byParts {g u v : Plane → ℝ} {w : Plane} {s : ℝ} (hs : 0 < s)
    (hg : Differentiable ℝ g) (hu : Differentiable ℝ u)
    (hgu : ∀ x, fderiv ℝ g x w = u x) (huv : ∀ x, fderiv ℝ u x w = v x)
    (hg2 : MemLp g 2 volume) (hu2 : MemLp u 2 volume) (hv2 : MemLp v 2 volume)
    (hut : MemLp u ⊤ volume) :
    ∫⁻ x, ‖u x‖ₑ ^ (s + 2) ≤
      ENNReal.ofReal (s + 1) * ∫⁻ x, ‖g x‖ₑ * ‖u x‖ₑ ^ s * ‖v x‖ₑ := by
  set B : ℝ := (eLpNorm u ⊤ volume).toReal with hB
  have hBae : ∀ᵐ x : Plane, ‖u x‖ ≤ B := by
    have h1 := ae_le_eLpNormEssSup (f := u) (μ := volume)
    have h2 := hut.eLpNorm_ne_top
    rw [eLpNorm_exponent_top hut.aestronglyMeasurable] at h2 hB
    filter_upwards [h1] with x hx
    rw [hB, ← toReal_eNorm]
    exact ENNReal.toReal_mono h2 hx
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  set ψ : ℝ → ℝ := fun t => |t| ^ s * t with hψ
  have hψd : ∀ t, HasDerivAt ψ ((s + 1) * |t| ^ s) t := hasDerivAt_abs_rpow_mul_self hs
  have hψc : Continuous ψ := (continuous_abs.rpow_const fun _ => Or.inr hs.le).mul continuous_id
  have hcomp : ∀ x, HasFDerivAt (fun y => ψ (u y))
      (((s + 1) * |u x| ^ s) • fderiv ℝ u x) x := fun x =>
    (hψd (u x)).comp_hasFDerivAt x (hu x).hasFDerivAt
  have hfd : ∀ x, fderiv ℝ (fun y => ψ (u y)) x w = (s + 1) * |u x| ^ s * v x := fun x => by
    rw [(hcomp x).fderiv, smul_apply, huv, smul_eq_mul]
  have hum : AEStronglyMeasurable u volume := hu2.aestronglyMeasurable
  have hpow : ∀ᵐ x : Plane, |u x| ^ s ≤ B ^ s := by
    filter_upwards [hBae] with x hx
    exact Real.rpow_le_rpow (abs_nonneg _) hx hs.le
  have hψ2 : MemLp (fun x => ψ (u x)) 2 volume := by
    refine hu2.of_le_mul (c := B ^ s) (hψc.comp_aestronglyMeasurable hum) ?_
    filter_upwards [hpow] with x hx
    rw [hψ, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hdψ2 : MemLp (fun x => (s + 1) * |u x| ^ s * v x) 2 volume := by
    refine hv2.of_le_mul (c := (s + 1) * B ^ s) ?_ ?_
    · have : Continuous fun t : ℝ => (s + 1) * |t| ^ s :=
        continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr hs.le)
      exact (this.comp_aestronglyMeasurable hum).mul hv2.aestronglyMeasurable
    filter_upwards [hpow] with x hx
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by linarith)) (norm_nonneg _)
  have key : ∫ x, g x * ((s + 1) * |u x| ^ s * v x) = -∫ x, u x * ψ (u x) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
      (f := g) (g := fun y => ψ (u y)) (v := w)
      (by simp only [hgu]; exact hu2.integrable_mul hψ2)
      (by simp only [hfd]; exact hg2.integrable_mul hdψ2)
      (hg2.integrable_mul hψ2)
      (fun x _ => hg x) (fun x _ => (hcomp x).differentiableAt)
    simpa only [hgu, hfd] using h
  have hpt : ∀ x, u x * ψ (u x) = |u x| ^ (s + 2) := fun x => by
    rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_two, sq_abs, hψ]
    ring
  have hint : Integrable (fun x => |u x| ^ (s + 2)) volume :=
    (hu2.integrable_mul hψ2).congr (Eventually.of_forall hpt)
  have hL : ∫⁻ x, ‖u x‖ₑ ^ (s + 2) = ENNReal.ofReal (∫ x, |u x| ^ (s + 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
  have h1 : ∫ x, |u x| ^ (s + 2) = -∫ x, g x * ((s + 1) * |u x| ^ s * v x) := by
    rw [key, neg_neg]
    exact (integral_congr_ae (Eventually.of_forall hpt)).symm
  rw [hL, h1, ← integral_neg]
  refine (Real.ofReal_le_eNorm _).trans ((eNorm_integral_le_lintegral_eNorm _).trans ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => le_of_eq ?_
  have hs1 : 0 ≤ s + 1 := by linarith
  have e : ‖(s + 1) * |u x| ^ s‖ₑ = ENNReal.ofReal (s + 1) * ‖u x‖ₑ ^ s := by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul hs1, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le]
  rw [eNorm_neg, eNorm_mul, eNorm_mul, e]
  ring

end Magnetic
