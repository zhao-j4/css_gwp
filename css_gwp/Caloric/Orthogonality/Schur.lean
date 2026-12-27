module

public import css_gwp.Magnetic.Parabolic.Norms
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Schur's test in heat-time

The integrals in heat-time used for the almost orthogonality estimate (paper, Section 3.2): the
kernel `(r/s)^{1/2} 1_{r<s}` is bounded on `L²_{ds/s}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

public section

namespace Magnetic.Ortho

/-! ### Power integrals -/

/-- `∫₀^T t^a dt = T^{a+1}/(a+1)` for `a > -1`, as a Lebesgue integral. -/
lemma lintegral_Ioo_rpow {a T : ℝ} (ha : -1 < a) (hT : 0 < T) :
    ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (t ^ a) = ENNReal.ofReal (T ^ (a + 1) / (a + 1)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ a) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
      (intervalIntegral.intervalIntegrable_rpow' ha)
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl ha),
    Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]

/-- Integrals against `ds/s`, with no measurability assumption on the integrand. -/
lemma lintegral_heatMeasure_eq (I : Set ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t, g t ∂heatMeasure I = ∫⁻ t in I, ENNReal.ofReal t⁻¹ * g t := by
  rw [heatMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

/-- The Schur kernel `(r/s)^{1/2}`, `r < s`. -/
@[expose] noncomputable def schurK (r s : ℝ) : ℝ≥0∞ :=
  if r < s then ENNReal.ofReal ((r / s) ^ (1 / 2 : ℝ)) else 0

/-- The Schur kernel is measurable. -/
lemma measurable_schurK : Measurable fun p : ℝ × ℝ => schurK p.1 p.2 :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const

/-- `∫_r^∞ (r/s)^{1/2} ds/s ≤ 2`, on any set of heat-times. -/
lemma lintegral_schurK_right {I : Set ℝ} {r : ℝ} (hr : 0 < r) :
    ∫⁻ s, schurK r s ∂heatMeasure I ≤ 2 := by
  have hpt : ∀ s, ENNReal.ofReal s⁻¹ * schurK r s ≤
      (Ioi r).indicator (fun s => ENNReal.ofReal (r ^ (1 / 2 : ℝ) * s ^ (-(3 / 2) : ℝ))) s := by
    intro s
    unfold schurK
    split_ifs with h
    · have hs : 0 < s := hr.trans h
      rw [indicator_of_mem (mem_Ioi.2 h), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [Real.div_rpow hr.le hs.le, show (-(3 / 2) : ℝ) = -1 - 1 / 2 by norm_num,
        Real.rpow_sub hs, Real.rpow_neg_one]
      ring
    · simp
  have hi : IntegrableOn (fun s : ℝ => r ^ (1 / 2 : ℝ) * s ^ (-(3 / 2) : ℝ)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hr).const_mul _
  rw [lintegral_heatMeasure_eq]
  refine (setLIntegral_le_lintegral I _).trans ((lintegral_mono hpt).trans ?_)
  rw [lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      mul_nonneg (by positivity) (Real.rpow_nonneg (hr.trans hs).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hr]
  refine le_of_eq ?_
  rw [show r ^ (1 / 2 : ℝ) * (-r ^ (-(3 / 2) + 1 : ℝ) / (-(3 / 2) + 1)) =
      2 * (r ^ (1 / 2 : ℝ) * r ^ (-(1 / 2) : ℝ)) by
    rw [show (-(3 / 2) + 1 : ℝ) = -(1 / 2) by norm_num]; ring,
    ← Real.rpow_add hr]
  norm_num

/-- `∫₀^s (r/s)^{1/2} dr/r ≤ 2`. -/
lemma lintegral_schurK_left {I : Set ℝ} (hI : I ⊆ Ioi 0) (hIm : MeasurableSet I) {s : ℝ}
    (hs : 0 < s) : ∫⁻ r, schurK r s ∂heatMeasure I ≤ 2 := by
  have hpt : ∀ r ∈ I, ENNReal.ofReal r⁻¹ * schurK r s ≤
      (Ioo 0 s).indicator
        (fun r => ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ))) r := by
    intro r hr
    have hr0 : 0 < r := hI hr
    unfold schurK
    split_ifs with h
    · rw [indicator_of_mem (show r ∈ Ioo 0 s from ⟨hr0, h⟩),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [Real.div_rpow hr0.le hs.le, Real.rpow_neg hs.le,
        show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hr0, Real.rpow_one]
      ring
    · simp
  rw [lintegral_heatMeasure_eq]
  refine (setLIntegral_mono' hIm hpt).trans ((setLIntegral_le_lintegral I _).trans ?_)
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop),
    lintegral_Ioo_rpow (by norm_num) hs, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  rw [show s ^ (-(1 / 2) : ℝ) * (s ^ (-(1 / 2) + 1 : ℝ) / (-(1 / 2) + 1)) =
      2 * (s ^ (-(1 / 2) : ℝ) * s ^ (1 / 2 : ℝ)) by
    rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num]; ring,
    ← Real.rpow_add hs]
  norm_num

/-! ### Schur's test -/

/-- Cauchy–Schwarz for `[0, ∞]`-valued functions. -/
lemma cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ ≤ (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using h

/-- `(x^{1/2})² = x` in `[0, ∞]`. -/
lemma sq_rpow_half (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- Schur's test for the kernel `(r/s)^{1/2} 1_{r<s}` on `L²_{ds/s}`. -/
lemma schur_near {I : Set ℝ} (hI : I ⊆ Ioi 0) (hIm : MeasurableSet I) {a b : ℝ → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ r, ∫⁻ s, schurK r s * a s * b r ∂heatMeasure I ∂heatMeasure I ≤
      2 * (∫⁻ s, a s ^ 2 ∂heatMeasure I) ^ (1 / 2 : ℝ) *
        (∫⁻ r, b r ^ 2 ∂heatMeasure I) ^ (1 / 2 : ℝ) := by
  set μ := heatMeasure I with hμ
  have : SFinite μ := by rw [hμ, heatMeasure]; infer_instance
  have hpos : ∀ᵐ r ∂μ, 0 < r :=
    (ae_heatMeasure_iff hIm hI).2 (ae_restrict_of_forall_mem hIm hI)
  have hK : Measurable fun p : ℝ × ℝ => schurK p.1 p.2 := measurable_schurK
  have hKr : ∀ r, Measurable (schurK r) := fun r => hK.comp measurable_prodMk_left
  set G : ℝ → ℝ≥0∞ := fun r => ∫⁻ s, schurK r s * a s ^ 2 ∂μ with hG
  have hGm : Measurable G :=
    Measurable.lintegral_prod_right' (ν := μ) (f := fun p : ℝ × ℝ => schurK p.1 p.2 * a p.2 ^ 2)
      (hK.mul ((ha.comp measurable_snd).pow_const 2))
  have hinner : ∀ᵐ r ∂μ, ∫⁻ s, schurK r s * a s * b r ∂μ ≤
      (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (b r * G r ^ (1 / 2 : ℝ)) := by
    filter_upwards [hpos] with r hr
    rw [lintegral_mul_const (f := fun s => schurK r s * a s) _ ((hKr r).mul ha)]
    have h : ∫⁻ s, schurK r s * a s ∂μ ≤ (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * G r ^ (1 / 2 : ℝ) := by
      have hsplit : ∀ s, schurK r s * a s =
          schurK r s ^ (1 / 2 : ℝ) * (schurK r s ^ (1 / 2 : ℝ) * a s) := fun s => by
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
        norm_num
      simp_rw [hsplit]
      refine (cauchy_schwarz ((hKr r).pow_const _).aemeasurable
        (((hKr r).pow_const _).mul ha).aemeasurable).trans ?_
      simp only [Pi.mul_apply, mul_pow, sq_rpow_half]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (lintegral_schurK_right hr) (by norm_num : (0 : ℝ) ≤ 1 / 2)) _
    refine (mul_le_mul_left h _).trans_eq (by ring)
  have hsum : ∫⁻ r, G r ∂μ ≤ 2 * ∫⁻ s, a s ^ 2 ∂μ := by
    rw [hG]
    have hunc : Measurable (Function.uncurry fun r s => schurK r s * a s ^ 2) :=
      hK.mul ((ha.comp measurable_snd).pow_const 2)
    rw [lintegral_lintegral_swap hunc.aemeasurable,
      ← lintegral_const_mul _ (ha.pow_const 2)]
    refine lintegral_mono_ae ?_
    filter_upwards [hpos] with s hs
    rw [lintegral_mul_const (f := fun r => schurK r s) _ (hK.comp measurable_prodMk_right)]
    exact mul_le_mul_left (lintegral_schurK_left hI hIm hs) _
  refine (lintegral_mono_ae hinner).trans ?_
  rw [lintegral_const_mul (f := fun r => b r * G r ^ (1 / 2 : ℝ)) _ (hb.mul (hGm.pow_const _))]
  refine (mul_le_mul_right (cauchy_schwarz hb.aemeasurable (hGm.pow_const _).aemeasurable) _).trans ?_
  simp only [sq_rpow_half]
  refine (mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow hsum (by norm_num)) _) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h2 : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
    norm_num
  have h3 : ∀ x y : ℝ≥0∞, (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (y * ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * x)) =
      2 * x * y := fun x y => by
    calc _ = (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * x * y := by ring
      _ = _ := by rw [h2]
  exact h3 _ _

/-- `∫ t^{1/4} a(t) dt/t ≤ (2 S^{1/2})^{1/2} ‖a‖_{L²_{ds/s}}` on a subinterval of `(0, S)`. -/
lemma lintegral_quarter_le {s₁ s₂ S : ℝ} (hS : 0 < S) (h1 : 0 ≤ s₁) (h2 : s₂ ≤ S)
    {a : ℝ → ℝ≥0∞} (ha : Measurable a) :
    ∫⁻ t, ENNReal.ofReal (t ^ (1 / 4 : ℝ)) * a t ∂heatMeasure (Ioo s₁ s₂) ≤
      ENNReal.ofReal (2 * S ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫⁻ t, a t ^ 2 ∂heatMeasure (Ioo s₁ s₂)) ^ (1 / 2 : ℝ) := by
  refine (cauchy_schwarz (by fun_prop) ha.aemeasurable).trans (mul_le_mul_left
    (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
  rw [lintegral_heatMeasure_eq]
  refine (lintegral_mono_set (Ioo_subset_Ioo h1 h2)).trans (le_of_eq ?_)
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun t => ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)))
    fun t ht => ?_, lintegral_Ioo_rpow (by norm_num) hS]
  · congr 1
    rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num]
    ring
  · have ht0 : 0 < t := ht.1
    change ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t ^ (1 / 4 : ℝ)) ^ 2 = _
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_neg_one, ← Real.rpow_add ht0]
    norm_num

end Magnetic.Ortho
