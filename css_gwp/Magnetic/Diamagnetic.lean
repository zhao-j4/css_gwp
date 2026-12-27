module

public import css_gwp.Magnetic.Analysis.WeakDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/-!
# The diamagnetic inequality

If `Ψ = 𝐃_v Φ` weakly on an open set `Ω`, then `∂_v |Φ| = Re (conj Φ Ψ) / |Φ|` weakly on `Ω`,
and hence `|∂_v |Φ|| ≤ |Ψ|`. The proof applies the chain rule to `√(|z|² + ε²)` and lets `ε → 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate RealInnerProductSpace

public section

namespace Magnetic

/-- The derivative of the regularised modulus `√(|z|² + ε²)`. -/
private lemma hasFDerivAt_sqrt_norm_sq {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    HasFDerivAt (fun w : ℂ => Real.sqrt (‖w‖ ^ 2 + ε ^ 2))
      ((Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ • innerSL ℝ z) z := by
  have h0 : ‖z‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).add_const (ε ^ 2)).sqrt h0
  refine h.congr_fderiv ?_
  ext w
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp

/-- The chain rule for the regularised modulus of a field with a weak covariant derivative. -/
private lemma hasWeakDeriv_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) {A : E → E →L[ℝ] ℝ} {v : E} {Φ Ψ : E → ℂ}
    (h : HasWeakCovD Ω A v Φ Ψ) {ε : ℝ} (hε : 0 < ε) :
    HasWeakDeriv Ω v (fun x => Real.sqrt (‖Φ x‖ ^ 2 + ε ^ 2))
      (fun x => (conj (Φ x) * Ψ x).re / Real.sqrt (‖Φ x‖ ^ 2 + ε ^ 2)) := by
  have hT : ContDiff ℝ 1 (fun w : ℂ => Real.sqrt (‖w‖ ^ 2 + ε ^ 2)) :=
    ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun w => by positivity
  have hC : ∀ z : ℂ, ‖fderiv ℝ (fun w : ℂ => Real.sqrt (‖w‖ ^ 2 + ε ^ 2)) z‖ ≤ 1 := by
    intro z
    have hs : 0 < Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [(hasFDerivAt_sqrt_norm_sq hε z).fderiv, norm_smul, norm_inv,
      Real.norm_of_nonneg hs.le, innerSL_apply_norm, inv_mul_le_one₀ hs]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  refine (h.2.comp_smooth hΩ hT hC).congr_right hΩ.measurableSet fun x _ => ?_
  have hre : ⟪Φ x, Ψ x + Complex.I * (A x v : ℂ) * Φ x⟫ = (conj (Φ x) * Ψ x).re := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  simp only [(hasFDerivAt_sqrt_norm_sq hε (Φ x)).fderiv, smul_apply,
    innerSL_apply_apply, hre, smul_eq_mul, inv_mul_eq_div]

section Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Diamagnetic inequality** (paper, diamagnetic lemma), in distribution, in any direction `v`
of any domain `Ω`: `∂_v |Φ| = Re (conj Φ 𝐃_vΦ) / |Φ|` weakly, and `|∂_v |Φ|| ≤ |𝐃_vΦ|`. -/
theorem diamagnetic {Ω : Set E} (hΩ : IsOpen Ω) {A : E → E →L[ℝ] ℝ} {v : E} {Φ Ψ : E → ℂ}
    (h : HasWeakCovD Ω A v Φ Ψ) :
    HasWeakDeriv Ω v (fun x => ‖Φ x‖) (fun x => (conj (Φ x) * Ψ x).re / ‖Φ x‖) ∧
      ∀ x, |(conj (Φ x) * Ψ x).re / ‖Φ x‖| ≤ ‖Ψ x‖ := by
  have hnum : ∀ x, |(conj (Φ x) * Ψ x).re| ≤ ‖Φ x‖ * ‖Ψ x‖ := fun x => by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, RCLike.norm_conj]
  have hdiv : ∀ x (t : ℝ), 0 ≤ t → ‖Φ x‖ ≤ t → |(conj (Φ x) * Ψ x).re / t| ≤ ‖Ψ x‖ := by
    intro x t ht hle
    rw [abs_div, abs_of_nonneg ht]
    refine div_le_of_le_mul₀ ht (norm_nonneg _) ((hnum x).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  refine ⟨?_, fun x => hdiv x _ (norm_nonneg _) le_rfl⟩
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    rw [hεdef]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)
  have hΨ : LocallyIntegrableOn Ψ Ω := by
    have h2 := h.2.2.1.sub (h.1.smul Complex.I)
    refine h2.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlim : ∀ x, Tendsto (fun n => Real.sqrt (‖Φ x‖ ^ 2 + ε n ^ 2)) atTop (𝓝 ‖Φ x‖) := by
    intro x
    have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := ((h0.pow 2).const_add (‖Φ x‖ ^ 2)).sqrt
    simpa [Real.sqrt_sq (norm_nonneg (Φ x))] using h1
  refine HasWeakDeriv.of_tendsto_ae (P := fun x => ‖Φ x‖ + 1) (Q := fun x => ‖Ψ x‖)
    hΩ.measurableSet (fun n => hasWeakDeriv_sqrt hΩ h (hε n))
    (h.2.1.norm.add (locallyIntegrableOn_const 1)) hΨ.norm
    (fun n => Eventually.of_forall fun x => ?_) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall hlim) (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by positivity)]
    have h1 := hε1 n
    have h2 := (hε n).le
    have h3 := norm_nonneg (Φ x)
    nlinarith only [h1, h2, h3]
  · exact hdiv x _ (Real.sqrt_nonneg _)
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
  · rcases eq_or_ne (Φ x) 0 with h0 | h0
    · simp [h0]
    · exact tendsto_const_nhds.div (hlim x) (norm_ne_zero_iff.2 h0)

end Distribution

end Magnetic
