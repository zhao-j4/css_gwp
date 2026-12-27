/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.LpSpace

/-!
Excerpt of the file `TauCeti/Analysis/Distribution/SchwartzSpace/Fourier.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open scoped FourierTransform SchwartzMap RealInnerProductSpace Real Laplacian LineDeriv
open FourierTransform MeasureTheory

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

section NotCompleteSpace

variable [NormedSpace ℂ F]

/-- Into a space which is not complete, the Fourier transform of a Schwartz function is `0`: the
Bochner integral defining it is `0`. -/
theorem fourier_eq_zero_of_not_completeSpace (hF : ¬CompleteSpace F) (f : 𝓢(E, F)) : 𝓕 f = 0 := by
  ext ξ
  simp [fourier_coe, Real.fourier_eq, integral_of_not_completeSpace hF]

/-- Into a space which is not complete, the inverse Fourier transform of a Schwartz function is
`0`. -/
theorem fourierInv_eq_zero_of_not_completeSpace (hF : ¬CompleteSpace F) (f : 𝓢(E, F)) :
    𝓕⁻ f = 0 := by
  ext ξ
  simp [fourierInv_coe, Real.fourierInv_eq, integral_of_not_completeSpace hF]

end NotCompleteSpace

variable [InnerProductSpace ℂ F] [CompleteSpace F]

end SchwartzMap

namespace SchwartzMap

end SchwartzMap
