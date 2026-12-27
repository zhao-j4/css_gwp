module

public import css_gwp.Magnetic.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import css_gwp.Caloric.GradientSmoothing.Tools
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Elementary integrals and weights for the Picard step
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Magnetic.PicardStep

/-! ### Elementary integrals -/

/-- `(s - r)^b` is integrable on `(0, s)` for `b > -1`. -/
theorem integrable_sub_rpow {s b : ℝ} (hb : -1 < b) :
    IntervalIntegrable (fun r => (s - r) ^ b) volume 0 s := by
  have := (intervalIntegral.intervalIntegrable_rpow' (a := s) (b := 0) hb).comp_sub_left s
  simpa using this

/-- `∫₀^s r^{-c} dr`. -/
theorem integral_rpow_neg {s c : ℝ} (hc : c < 1) :
    ∫ r in (0 : ℝ)..s, r ^ (-c) = s ^ (1 - c) / (1 - c) := by
  rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
    show -c + 1 = 1 - c by ring]

/-- `∫₀^s (s - r)^{-c} dr`. -/
theorem integral_sub_rpow_neg {s c : ℝ} (hc : c < 1) :
    ∫ r in (0 : ℝ)..s, (s - r) ^ (-c) = s ^ (1 - c) / (1 - c) := by
  rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-c)) s, sub_self, sub_zero,
    integral_rpow_neg hc]

/-- A bound for a lower integral from a bound for the interval integral. -/
theorem lintegral_le_of_integral {s : ℝ} (hs : 0 ≤ s) {h : ℝ → ℝ}
    (hi : IntervalIntegrable h volume 0 s) (h0 : ∀ r ∈ Ioo 0 s, 0 ≤ h r) {I : ℝ}
    (hI : ∫ r in (0 : ℝ)..s, h r ≤ I) :
    ∫⁻ r in Ioo 0 s, ENNReal.ofReal (h r) ≤ ENNReal.ofReal I := by
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs).1 hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h0))]
  refine ENNReal.ofReal_le_ofReal ?_
  rwa [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo] at hI

/-- `e^{-x} ≤ x^{-1/4}`. -/
theorem exp_neg_le_rpow {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x ^ (-(1 / 4) : ℝ) := by
  rcases le_or_gt x 1 with h | h
  · exact (Real.exp_le_one_iff.2 (by linarith)).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h (by norm_num))
  · have h1 : Real.exp (-x) ≤ x ^ (-1 : ℝ) := by
      rw [Real.exp_neg, Real.rpow_neg_one]
      exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le h.le (by norm_num))

/-- `x^{-c} ≤ 2^c s^{-c}` for `x ≥ s/2`. -/
theorem rpow_neg_le_half {s x c : ℝ} (hs : 0 < s) (hx : s / 2 ≤ x) (hc : 0 ≤ c) :
    x ^ (-c) ≤ 2 ^ c * s ^ (-c) := by
  refine (Real.rpow_le_rpow_of_nonpos (half_pos hs) hx (neg_nonpos.2 hc)).trans_eq ?_
  rw [Real.div_rpow hs.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]

/-- `2^c ≤ 2` for `c ≤ 1`. -/
theorem two_rpow_le {c : ℝ} (hc : c ≤ 1) : (2 : ℝ) ^ c ≤ 2 := by
  simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hc

/-- `x^{-c} ≤ 2 s^{-c}` for `x ≥ s/2`, `c ≤ 1`. -/
theorem rpow_neg_le_two {s x c : ℝ} (hs : 0 < s) (hx : s / 2 ≤ x) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) : x ^ (-c) ≤ 2 * s ^ (-c) :=
  (rpow_neg_le_half hs hx hc).trans
    (mul_le_mul_of_nonneg_right (two_rpow_le hc1) (Real.rpow_nonneg hs.le _))

/-- `s^{m/2} x^{-m/2} ≤ 2^{m/2}` for `x ≥ s/2`. -/
theorem ratio_le {s x c : ℝ} (hs : 0 < s) (hx : s / 2 ≤ x) (hc : 0 ≤ c) :
    s ^ c * x ^ (-c) ≤ 2 ^ c := by
  refine (mul_le_mul_of_nonneg_left (rpow_neg_le_half hs hx hc)
    (Real.rpow_nonneg hs.le _)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, mul_one]

/-- The weighted bound for the integrand, away from `r = 0`. -/
theorem weight_near {s r μ m : ℝ} (hr : 0 < r) (hrs : r < s) (h : s / 2 ≤ r) (hμ : 0 < μ)
    (hm : 0 ≤ m) :
    s ^ (m / 2) * Real.exp (-(μ * (s - r))) *
        ((s - r) ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 4) - m / 2) + r ^ (-(1 / 2) - m / 2)) ≤
      2 * 2 ^ (m / 2) * μ ^ (-(1 / 4) : ℝ) *
        (s ^ (-(1 / 4) : ℝ) * (s - r) ^ (-(3 / 4) : ℝ) +
          s ^ (-(1 / 2) : ℝ) * (s - r) ^ (-(1 / 4) : ℝ)) := by
  have hs : 0 < s := hr.trans hrs
  have ht : 0 < s - r := sub_pos.2 hrs
  set t := s - r with htd
  have he : Real.exp (-(μ * t)) ≤ μ ^ (-(1 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ) := by
    rw [← Real.mul_rpow hμ.le ht.le]
    exact exp_neg_le_rpow (mul_pos hμ ht)
  have e1 : r ^ (-(1 / 4) - m / 2) = r ^ (-(1 / 4) : ℝ) * r ^ (-(m / 2)) := by
    rw [← Real.rpow_add hr, sub_eq_add_neg]
  have e2 : r ^ (-(1 / 2) - m / 2) = r ^ (-(1 / 2) : ℝ) * r ^ (-(m / 2)) := by
    rw [← Real.rpow_add hr, sub_eq_add_neg]
  have e3 : t ^ (-(3 / 4) : ℝ) = t ^ (-(1 / 4) : ℝ) * t ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have hR := ratio_le hs h (div_nonneg hm zero_le_two)
  have h4 := rpow_neg_le_two (c := 1 / 4) hs h (by norm_num) (by norm_num)
  have h2 := rpow_neg_le_two (c := 1 / 2) hs h (by norm_num) (by norm_num)
  have p1 : ∀ z : ℝ, 0 ≤ t ^ z := fun z => Real.rpow_nonneg ht.le z
  have p2 : ∀ z : ℝ, 0 ≤ r ^ z := fun z => Real.rpow_nonneg hr.le z
  have p3 : ∀ z : ℝ, 0 ≤ s ^ z := fun z => Real.rpow_nonneg hs.le z
  have p4 : 0 ≤ μ ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hμ.le _
  have key : t ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 4) : ℝ) + r ^ (-(1 / 2) : ℝ) ≤
      2 * (s ^ (-(1 / 4) : ℝ) * t ^ (-(1 / 2) : ℝ) + s ^ (-(1 / 2) : ℝ)) := by
    have := mul_le_mul_of_nonneg_left h4 (p1 (-(1 / 2)))
    linarith
  calc s ^ (m / 2) * Real.exp (-(μ * t)) *
        (t ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 4) - m / 2) + r ^ (-(1 / 2) - m / 2))
      = (s ^ (m / 2) * r ^ (-(m / 2))) * Real.exp (-(μ * t)) *
          (t ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 4) : ℝ) + r ^ (-(1 / 2) : ℝ)) := by
        rw [e1, e2]; ring
    _ ≤ 2 ^ (m / 2) * (μ ^ (-(1 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ)) *
          (2 * (s ^ (-(1 / 4) : ℝ) * t ^ (-(1 / 2) : ℝ) + s ^ (-(1 / 2) : ℝ))) := by
        refine mul_le_mul (mul_le_mul hR he (Real.exp_pos _).le
          (Real.rpow_nonneg zero_le_two _)) key (add_nonneg (mul_nonneg (p1 _) (p2 _)) (p2 _))
          (mul_nonneg (Real.rpow_nonneg zero_le_two _) (mul_nonneg p4 (p1 _)))
    _ = _ := by rw [e3]; ring

/-- The weighted bound for the integrand, close to `r = 0`. -/
theorem weight_far {s r μ m : ℝ} (hr : 0 < r) (h : r ≤ s / 2) (hμ : 0 < μ) (hm : 0 ≤ m) :
    s ^ (m / 2) * Real.exp (-(μ * (s - r))) *
        ((s - r) ^ (-(m + 1) / 2) * r ^ (-(1 / 4) : ℝ) +
          (s - r) ^ (-m / 2) * r ^ (-(1 / 2) : ℝ)) ≤
      4 * 2 ^ (m / 2) * μ ^ (-(1 / 4) : ℝ) *
        (s ^ (-(3 / 4) : ℝ) * r ^ (-(1 / 4) : ℝ) +
          s ^ (-(1 / 4) : ℝ) * r ^ (-(1 / 2) : ℝ)) := by
  have hs : 0 < s := by linarith
  have ht' : s / 2 ≤ s - r := by linarith
  have ht : 0 < s - r := (half_pos hs).trans_le ht'
  set t := s - r with htd
  have he : Real.exp (-(μ * t)) ≤ μ ^ (-(1 / 4) : ℝ) * (2 * s ^ (-(1 / 4) : ℝ)) := by
    refine (exp_neg_le_rpow (mul_pos hμ ht)).trans ?_
    rw [Real.mul_rpow hμ.le ht.le]
    exact mul_le_mul_of_nonneg_left
      (rpow_neg_le_two hs ht' (by norm_num) (by norm_num)) (Real.rpow_nonneg hμ.le _)
  have e1 : t ^ (-(m + 1) / 2) = t ^ (-(1 / 2) : ℝ) * t ^ (-(m / 2)) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have e2 : t ^ (-m / 2) = t ^ (-(m / 2)) := by rw [neg_div]
  have e3 : s ^ (-(3 / 4) : ℝ) = s ^ (-(1 / 4) : ℝ) * s ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  have hR := ratio_le hs ht' (div_nonneg hm zero_le_two)
  have h2 := rpow_neg_le_two (c := 1 / 2) hs ht' (by norm_num) (by norm_num)
  have p1 : ∀ z : ℝ, 0 ≤ t ^ z := fun z => Real.rpow_nonneg ht.le z
  have p2 : ∀ z : ℝ, 0 ≤ r ^ z := fun z => Real.rpow_nonneg hr.le z
  have p3 : ∀ z : ℝ, 0 ≤ s ^ z := fun z => Real.rpow_nonneg hs.le z
  have p4 : 0 ≤ μ ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hμ.le _
  have key : t ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 4) : ℝ) + r ^ (-(1 / 2) : ℝ) ≤
      2 * (s ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 4) : ℝ) + r ^ (-(1 / 2) : ℝ)) := by
    have := mul_le_mul_of_nonneg_right h2 (p2 (-(1 / 4)))
    have := p2 (-(1 / 2))
    linarith
  calc s ^ (m / 2) * Real.exp (-(μ * t)) *
        (t ^ (-(m + 1) / 2) * r ^ (-(1 / 4) : ℝ) + t ^ (-m / 2) * r ^ (-(1 / 2) : ℝ))
      = (s ^ (m / 2) * t ^ (-(m / 2))) * Real.exp (-(μ * t)) *
          (t ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 4) : ℝ) + r ^ (-(1 / 2) : ℝ)) := by
        rw [e1, e2]; ring
    _ ≤ 2 ^ (m / 2) * (μ ^ (-(1 / 4) : ℝ) * (2 * s ^ (-(1 / 4) : ℝ))) *
          (2 * (s ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 4) : ℝ) + r ^ (-(1 / 2) : ℝ))) := by
        refine mul_le_mul (mul_le_mul hR he (Real.exp_pos _).le
          (Real.rpow_nonneg zero_le_two _)) key (add_nonneg (mul_nonneg (p1 _) (p2 _)) (p2 _))
          (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (mul_nonneg p4 (mul_nonneg zero_le_two (p3 _))))
    _ = _ := by rw [e3]; ring

end Magnetic.PicardStep
