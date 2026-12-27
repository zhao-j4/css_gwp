module

public import css_gwp.Caloric.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Grönwall's inequality with a singular kernel

The integral inequality `E(s) ≤ a + ∫₀^s k r^{-1/2} E(r) dr` implies a bound on `E`. The proof uses
the exponentially weighted supremum, so no measurability of `E` is needed.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `∫₀^s k r^{-1/2} e^{4k√r} dr = (e^{4k√s} - 1) / 2`, as a lower integral. -/
private lemma lintegral_gronwall_weight {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    ∫⁻ r in Ioo 0 s, ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ) * Real.exp (4 * k * √r)) =
      ENNReal.ofReal ((Real.exp (4 * k * √s) - 1) / 2) := by
  set g : ℝ → ℝ := fun r => Real.exp (4 * k * √r) / 2
  set g' : ℝ → ℝ := fun r => k * r ^ (-(1 / 2) : ℝ) * Real.exp (4 * k * √r)
  have hcont : ContinuousOn g (Icc 0 s) :=
    (by fun_prop : Continuous g).continuousOn
  have hderiv : ∀ r ∈ Ioo 0 s, HasDerivAt g (g' r) r := by
    intro r hr
    have h := (((Real.hasDerivAt_sqrt hr.1.ne').const_mul (4 * k)).exp).div_const 2
    refine h.congr_deriv ?_
    simp only [g']
    rw [Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow]
    have : √r ≠ 0 := (Real.sqrt_pos.2 hr.1).ne'
    field_simp
    ring
  have hpos : ∀ r ∈ Ioo 0 s, 0 ≤ g' r := fun r hr => by
    have := Real.rpow_nonneg hr.1.le (-(1 / 2) : ℝ)
    positivity
  have hint : IntegrableOn g' (Ioc 0 s) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos
  have hint' : IntervalIntegrable g' volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).2 hint
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hcont hderiv hint'
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo hpos), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs.le, hftc]
  simp only [g, Real.sqrt_zero, mul_zero, Real.exp_zero]
  congr 1
  ring

/-- Grönwall's inequality with the kernel `k r^{-1/2}`: if `E` is bounded by a finite constant and
`E(s) ≤ a + ∫₀^s k r^{-1/2} E(r) dr` on `(0, S)`, then `E(s) ≤ 2 e^{4k S^{1/2}} a`. No
measurability of `E` is needed. -/
theorem gronwall_sqrt {S k : ℝ} (hk : 0 ≤ k) {a M : ℝ≥0∞} (hM : M ≠ ⊤) {E : ℝ → ℝ≥0∞}
    (hb : ∀ s ∈ Ioo 0 S, E s ≤ M)
    (h : ∀ s ∈ Ioo 0 S, E s ≤ a + ∫⁻ r in Ioo 0 s, ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) * E r) :
    ∀ s ∈ Ioo 0 S, E s ≤ ENNReal.ofReal (2 * Real.exp (4 * k * S ^ (1 / 2 : ℝ))) * a := by
  intro s hs
  rcases hk.eq_or_lt with rfl | hk
  · have h' := h s hs
    simp only [zero_mul, ENNReal.ofReal_zero, lintegral_zero, add_zero] at h'
    refine h'.trans (le_mul_of_one_le_left' ?_)
    simp
  set w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (4 * k * √r)) with hw
  set w' : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-(4 * k * √r))) with hw'
  have hww : ∀ r, w r * w' r = 1 := fun r => by
    simp only [hw, hw']
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  set W : ℝ≥0∞ := ⨆ r ∈ Ioo 0 S, w' r * E r with hW
  have hWtop : W ≠ ⊤ := by
    refine ne_top_of_le_ne_top hM (iSup₂_le fun r hr => ?_)
    refine (mul_le_of_le_one_left' ?_).trans (hb r hr)
    simp only [hw']
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hEW : ∀ r ∈ Ioo 0 S, E r ≤ w r * W := fun r hr => by
    calc E r = w r * (w' r * E r) := by rw [← mul_assoc, hww, one_mul]
      _ ≤ w r * W := by
        gcongr
        exact le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 S) => w' r * E r) r hr
  have hWa : W ≤ a + W / 2 := by
    refine iSup₂_le fun t ht => ?_
    have hI : ∫⁻ r in Ioo 0 t, ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) * E r ≤
        w t * (W / 2) := by
      calc ∫⁻ r in Ioo 0 t, ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) * E r
          ≤ ∫⁻ r in Ioo 0 t,
              ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ) * Real.exp (4 * k * √r)) * W := by
            refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
            have h0 : 0 ≤ k * r ^ (-(1 / 2) : ℝ) :=
              mul_nonneg hk.le (Real.rpow_nonneg hr.1.le _)
            rw [ENNReal.ofReal_mul h0, mul_assoc]
            gcongr
            exact hEW r ⟨hr.1, hr.2.trans ht.2⟩
        _ = ENNReal.ofReal ((Real.exp (4 * k * √t) - 1) / 2) * W := by
            rw [lintegral_mul_const' _ _ hWtop, lintegral_gronwall_weight hk ht.1]
        _ ≤ ENNReal.ofReal (Real.exp (4 * k * √t) / 2) * W := by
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
          refine mul_le_of_le_one_left' ?_
          simp only [hw']
          rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
          positivity
  have hW2 : W ≤ 2 * a := by
    have hhalf : W / 2 ≠ ⊤ := ENNReal.div_ne_top hWtop two_ne_zero
    have h1 : W / 2 + W / 2 ≤ a + W / 2 := by rwa [ENNReal.add_halves]
    have h2 : W / 2 ≤ a := (ENNReal.add_le_add_iff_right hhalf).1 h1
    calc W = W / 2 + W / 2 := (ENNReal.add_halves W).symm
      _ ≤ a + a := add_le_add h2 h2
      _ = 2 * a := (two_mul a).symm
  have hwS : w s ≤ ENNReal.ofReal (Real.exp (4 * k * S ^ (1 / 2 : ℝ))) := by
    simp only [hw]
    rw [← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2.le) (by positivity)
  calc E s ≤ w s * W := hEW s hs
    _ ≤ ENNReal.ofReal (Real.exp (4 * k * S ^ (1 / 2 : ℝ))) * (2 * a) := mul_le_mul' hwS hW2
    _ = ENNReal.ofReal (2 * Real.exp (4 * k * S ^ (1 / 2 : ℝ))) * a := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

end Magnetic
