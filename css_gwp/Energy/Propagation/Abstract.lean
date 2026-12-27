module

public import css_gwp.Caloric.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Abstract lemmas for the propagation of frequency envelopes

Perturbation of slowly varying functions, the iteration which replaces the continuity argument, the
integration of a differential inequality and Minkowski's inequality for two entries.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

public section

namespace Magnetic

/-- The weight `(s/S)^{1/1000}` is slowly varying. -/
theorem slowlyVarying_weight {S : ℝ} (hS : 0 < S) :
    SlowlyVarying S fun s => ENNReal.ofReal ((s / S) ^ (1 / 1000 : ℝ)) := by
  intro s hs s' hs'
  have h1 : (s / S) ^ (1 / 1000 : ℝ) = (s / s') ^ (1 / 1000 : ℝ) * (s' / S) ^ (1 / 1000 : ℝ) := by
    rw [← Real.mul_rpow (div_nonneg hs.1.le hs'.1.le) (div_nonneg hs'.1.le hS.le),
      div_mul_div_cancel₀ hs'.1.ne']
  change ENNReal.ofReal _ ≤ _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (le_max_of_le_left (Real.rpow_nonneg
    (div_nonneg hs'.1.le hs.1.le) _)), h1]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (div_nonneg hs'.1.le hS.le) _))

/-- A constant multiple of a slowly varying function is slowly varying. -/
theorem SlowlyVarying.const_mul_envelope {S : ℝ} {c : ℝ → ℝ≥0∞} (hc : SlowlyVarying S c)
    (a : ℝ≥0∞) : SlowlyVarying S fun s => a * c s := fun s hs s' hs' => by
  refine (mul_le_mul_right (hc s hs s' hs') a).trans_eq ?_
  exact mul_left_comm _ _ _

/-- A sum of slowly varying functions is slowly varying. -/
theorem SlowlyVarying.add_envelope {S : ℝ} {c d : ℝ → ℝ≥0∞} (hc : SlowlyVarying S c)
    (hd : SlowlyVarying S d) : SlowlyVarying S fun s => c s + d s := fun s hs s' hs' => by
  rw [mul_add]
  exact add_le_add (hc s hs s' hs') (hd s hs s' hs')

/-- If a bound `f ≤ l g` with `l ≥ 1` always improves to `f ≤ (1 + l/2) g`, and one such bound
holds, then `f ≤ 2 g`. -/
theorem le_two_mul_of_improve {ι : Type*} {f g : ι → ℝ≥0∞} (N : ℝ≥0)
    (h0 : ∀ i, f i ≤ N * g i)
    (step : ∀ l : ℝ≥0, 1 ≤ l → (∀ i, f i ≤ l * g i) → ∀ i, f i ≤ ((1 + l / 2 : ℝ≥0) : ℝ≥0∞) * g i)
    (i : ι) : f i ≤ 2 * g i := by
  set L : ℝ≥0 := max 1 N with hL
  let l : ℕ → ℝ≥0 := fun n => Nat.rec L (fun _ a => 1 + a / 2) n
  have hl : ∀ n, 1 ≤ l n ∧ (∀ i, f i ≤ ENNReal.ofNNReal (l n) * g i) ∧ l n ≤ 2 + L * 2⁻¹ ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨le_max_left _ _, fun i => (h0 i).trans ?_, ?_⟩
      · exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_right _ _)) _
      · change L ≤ 2 + L * 2⁻¹ ^ 0
        rw [pow_zero, mul_one]
        exact le_add_self
    | succ n ih =>
      refine ⟨le_self_add, step _ ih.1 ih.2.1, ?_⟩
      change 1 + l n / 2 ≤ 2 + L * 2⁻¹ ^ (n + 1)
      have h1 : l n / 2 ≤ (2 + L * 2⁻¹ ^ n) / 2 := by
        gcongr
        exact ih.2.2
      refine (add_le_add le_rfl h1).trans_eq ?_
      apply NNReal.eq
      push_cast
      ring
  rcases eq_or_ne (g i) ⊤ with hg | hg
  · rw [hg, ENNReal.mul_top two_ne_zero]
    exact le_top
  have hlim : Tendsto (fun n : ℕ => ((2 + L * 2⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) * g i) atTop
      (𝓝 (2 * g i)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr hg)
    have h1 : Tendsto (fun n : ℕ => (2 + L * 2⁻¹ ^ n : ℝ≥0)) atTop (𝓝 (2 + L * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)))
    rw [mul_zero, add_zero] at h1
    exact ENNReal.tendsto_coe.2 h1
  exact ge_of_tendsto' hlim fun n =>
    ((hl n).2.1 i).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 (hl n).2.2) _)

/-- Removal of the perturbation of an envelope. -/
theorem le_two_mul_of_forall_pert {a c w : ℝ≥0∞} (hw : w ≠ ⊤)
    (h : ∀ δ : ℝ≥0, 0 < δ → a ≤ 2 * (c + δ * w)) : a ≤ 2 * c := by
  have hlim : Tendsto (fun δ : ℝ≥0 => 2 * (c + δ * w)) (𝓝[>] 0) (𝓝 (2 * c)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofNat_ne_top)
    have h1 : Tendsto (fun δ : ℝ≥0 => (δ : ℝ≥0∞) * w) (𝓝 0) (𝓝 (((0 : ℝ≥0) : ℝ≥0∞) * w)) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 tendsto_id) (Or.inr hw)
    rw [ENNReal.coe_zero, zero_mul] at h1
    have h2 := (tendsto_const_nhds (x := c)).add (h1.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    rwa [add_zero] at h2
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono h)

/-- Integration of `y' ≤ B c`, when `c` is bounded, measurable and `∫_0^T c ≤ ε`. -/
theorem le_add_of_deriv_le_control {T ε B : ℝ} {y : ℝ → ℝ} {c : ℝ → ℝ≥0∞} {M : ℝ≥0}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hy : ContinuousOn y (Icc 0 T)) (hc : Measurable c)
    (hcM : ∀ t ∈ Ioo 0 T, c t ≤ M) (hint : ∫⁻ t in Ioo 0 T, c t ≤ ENNReal.ofReal ε)
    (hd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t ∧ |deriv y t| ≤ B * (c t).toReal)
    {t : ℝ} (ht : t ∈ Icc 0 T) : y t ≤ y 0 + B * ε := by
  have hlt : ∀ᵐ r ∂volume.restrict (Ioo 0 T), c r < ⊤ :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr =>
      (hcM r hr).trans_lt ENNReal.coe_lt_top)
  have hfin : ∫⁻ r in Ioo 0 T, c r ≠ ⊤ := (hint.trans_lt ENNReal.ofReal_lt_top).ne
  have hi : IntegrableOn (fun r => (c r).toReal) (Ioo 0 T) :=
    integrable_toReal_of_lintegral_ne_top hc.aemeasurable hfin
  have hiI : ∫ r in Ioo 0 T, (c r).toReal ≤ ε := by
    rw [integral_toReal hc.aemeasurable hlt]
    exact ENNReal.toReal_le_of_le_ofReal hε hint
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hit : IntegrableOn (fun r => B * (c r).toReal) (Icc 0 t) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact (hi.mono_set hsub).const_mul B
  have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := y) (g' := deriv y)
    (φ := fun r => B * (c r).toReal) ht.1 (hy.mono (Icc_subset_Icc_right ht.2))
    (fun r hr => (hd r (hsub hr)).1.hasDerivAt.hasDerivWithinAt) hit
    (fun r hr => (le_abs_self _).trans (hd r (hsub hr)).2)
  have h2 : ∫ r in (0 : ℝ)..t, B * (c r).toReal ≤ B * ε := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((setIntegral_mono_set hi ?_ ?_).trans hiI) hB
    · exact Eventually.of_forall fun r => ENNReal.toReal_nonneg
    · exact Eventually.of_forall hsub
  linarith only [h1, h2]

/-- Minkowski's inequality in the second entry of `(a² + b²)^{1/2}`. -/
theorem rpow_sq_add_sq_add_le (a b η : ℝ≥0∞) :
    (a ^ 2 + (b + η) ^ 2) ^ (1 / 2 : ℝ) ≤ (a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) + η := by
  have h := ENNReal.Lp_add_le Finset.univ ![a, b] ![0, η] (p := 2) one_le_two
  have hη : (η ^ 2) ^ (2⁻¹ : ℝ) = η := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_inv_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one]
  simpa [Fin.sum_univ_two, hη] using h

end Magnetic
