/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
Excerpt of the file `TauCeti/Analysis/Distribution/SchwartzSpace/Convolution.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open scoped FourierTransform SchwartzMap ENNReal RealInnerProductSpace
open FourierTransform ContinuousLinearMap MeasureTheory
open scoped Convolution

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

section NotCompleteSpace

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]

/-- Into a space which is not complete, the convolution of Schwartz functions is `0`, as the
inverse Fourier transform defining it is. -/
theorem convolution_eq_zero_of_not_completeSpace_target (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (hF₃ : ¬CompleteSpace F₃) (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂)) : convolution B f g = 0 := by
  simp [convolution, fourierInv_eq_zero_of_not_completeSpace hF₃]

end NotCompleteSpace

/-- On Schwartz functions, the multiplier with a Schwartz symbol `σ` is convolution with the
Schwartz function `𝓕⁻ σ`. -/
theorem fourierMultiplierCLM_eq_convolution (σ : 𝓢(E, ℂ)) :
    fourierMultiplierCLM F σ = convolution (lsmul ℂ ℂ) (𝓕⁻ σ) := by
  ext1 φ
  by_cases hF : CompleteSpace F
  · rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(E, F))
        (convolution (lsmul ℂ ℂ) (𝓕⁻ σ) φ),
      fourier_convolution, fourier_fourierInv_eq, fourierMultiplierCLM_apply]
    congr 1
    ext ξ
    simp [smulLeftCLM_apply_apply σ.hasTemperateGrowth]
  · simp [fourierMultiplierCLM_apply, fourier_eq_zero_of_not_completeSpace hF,
      convolution_eq_zero_of_not_completeSpace_target _ hF]

/-- The multiplier with a Schwartz symbol `σ` on Schwartz functions, as an integral against the
kernel `𝓕⁻ σ`: `T_σ φ x = ∫ 𝓕⁻ σ (x - y) • φ y`. -/
theorem fourierMultiplierCLM_apply_eq_integral (σ : 𝓢(E, ℂ)) (φ : 𝓢(E, F)) (x : E) :
    fourierMultiplierCLM F σ φ x = ∫ y, 𝓕⁻ σ (x - y) • φ y := by
  by_cases hF : CompleteSpace F
  · rw [fourierMultiplierCLM_eq_convolution, convolution_apply, MeasureTheory.convolution_eq_swap]
    simp only [lsmul_apply]
  · simp [fourierMultiplierCLM_apply, fourier_eq_zero_of_not_completeSpace hF,
      integral_of_not_completeSpace hF]

end SchwartzMap
