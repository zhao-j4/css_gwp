module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Ladyzhenskaya's inequality on `ℝ²`

For `C¹` compactly supported `u : ℝ² → ℂ`, `‖u‖_{L⁴}² ≤ C ‖u‖_{L²} ‖Du‖_{L²}`.
Proof: Gagliardo–Nirenberg–Sobolev (`p = 1`, `n = 2`) applied to `‖u‖²`, then Hölder.
-/

@[expose] public section

open MeasureTheory ENNReal NNReal

namespace Magnetic

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma hasFDerivAt_normSq (u : E2 → ℂ) (hu : ContDiff ℝ 1 u) (x : E2) :
    HasFDerivAt (fun y => ‖u y‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (u x)).comp (fderiv ℝ u x)) x :=
  (hu.differentiable one_ne_zero x).hasFDerivAt.norm_sq

private lemma enorm_bilin_le (a : ℂ) (L : E2 →L[ℝ] ℂ) :
    ‖(2 : ℕ) • (innerSL ℝ a).comp L‖ₑ ≤ (2 : ℝ≥0∞) * ‖a‖ₑ * ‖L‖ₑ := by
  have h1 : ‖(2 : ℕ) • (innerSL ℝ a).comp L‖ ≤ 2 * ‖a‖ * ‖L‖ := by
    calc ‖(2 : ℕ) • (innerSL ℝ a).comp L‖ ≤ 2 * ‖(innerSL ℝ a).comp L‖ := by
          simpa using norm_nsmul_le (n := 2) (a := (innerSL ℝ a).comp L)
      _ ≤ 2 * (‖innerSL ℝ a‖ * ‖L‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * (‖a‖ * ‖L‖) := by
          gcongr; exact (innerSL ℝ a).opNorm_le_bound (norm_nonneg _) (by
            intro y; simpa [mul_comm] using norm_inner_le_norm (𝕜 := ℝ) a y)
      _ = 2 * ‖a‖ * ‖L‖ := by ring
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
  calc ENNReal.ofReal _ ≤ ENNReal.ofReal (2 * ‖a‖ * ‖L‖) := ENNReal.ofReal_le_ofReal h1
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
      simp

/-- **Ladyzhenskaya's inequality** on `ℝ²`. -/
theorem ladyzhenskaya :
    ∃ C : ℝ≥0, ∀ u : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u 4 volume ^ 2 ≤ C * eLpNorm u 2 volume * eLpNorm (fun x => fderiv ℝ u x) 2 volume := by
  have hfr : Module.finrank ℝ E2 = 2 := by simp
  have hp : NNReal.HolderConjugate (Module.finrank ℝ E2) (2 : ℝ≥0) := by
    rw [hfr]; exact_mod_cast (NNReal.HolderConjugate.two_two)
  refine ⟨eLpNormLESNormFDerivOneConst (volume : Measure E2) 2 * 2, fun u hu hc => ?_⟩
  set v : E2 → ℝ := fun y => ‖u y‖ ^ 2 with hv
  have hvc : ContDiff ℝ 1 v := hu.norm_sq ℝ
  have hvs : HasCompactSupport v := by
    exact hc.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp)
  have hG := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure E2) hvc hvs hp
  -- Hölder
  have hD : fderiv ℝ v = fun x => (2 : ℕ) • (innerSL ℝ (u x)).comp (fderiv ℝ u x) := by
    funext x; exact (hasFDerivAt_normSq u hu x).fderiv
  have hH : eLpNorm (fderiv ℝ v) 1 volume ≤ 2 * eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume := by
    rw [hD]
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (μ := (volume : Measure E2))
      (p := 2) (q := 2) (r := 1)
      (fun (a : ℂ) (L : E2 →L[ℝ] ℂ) => (2 : ℕ) • (innerSL ℝ a).comp L) (2 : ℝ≥0∞)
      (f := u) (g := fderiv ℝ u)
      (fun _ _ => by rw [← hD]; exact (hvc.continuous_fderiv one_ne_zero).aestronglyMeasurable)
      hu.continuous.aestronglyMeasurable
      ((hu.continuous_fderiv one_ne_zero).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => enorm_bilin_le _ _)
    exact this
  have hL : eLpNorm v 2 volume = eLpNorm u 4 volume ^ 2 := by
    have := eLpNorm_norm_rpow u hu.continuous.aestronglyMeasurable (μ := (volume : Measure E2))
      (p := 2) (q := 2) (by norm_num)
    have e : (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 := by
      rw [show ENNReal.ofReal 2 = 2 by simp]; norm_num
    rw [e] at this
    simpa [hv, Real.rpow_two, ENNReal.rpow_two] using this
  rw [← hL]
  calc eLpNorm v 2 volume ≤ _ := by
        simpa using hG
    _ ≤ (eLpNormLESNormFDerivOneConst (volume : Measure E2) 2 : ℝ≥0∞) *
          (2 * eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume) := by gcongr
    _ = _ := by push_cast; ring

end Magnetic
