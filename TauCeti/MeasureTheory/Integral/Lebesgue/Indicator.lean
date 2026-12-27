/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
Excerpt of the file `TauCeti/MeasureTheory/Integral/Lebesgue/Indicator.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

namespace MeasureTheory.Measure

open Set
open scoped symmDiff

end MeasureTheory.Measure

namespace MeasureTheory

open Set

end MeasureTheory

namespace TauCeti

open Function MeasureTheory Set
open scoped ENNReal symmDiff

section Pieces

variable {α ι F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]

/-- For `0 < r`, the `r`-th power of `‖1_s g‖ₑ` is the indicator of `s` applied to `‖g‖ₑ ^ r`. -/
theorem eNorm_indicator_rpow (s : Set α) (g : α → F) {r : ℝ} (hr : 0 < r) (x : α) :
    ‖s.indicator g x‖ₑ ^ r = s.indicator (fun y => ‖g y‖ₑ ^ r) x := by
  by_cases hx : x ∈ s <;> simp [hx, ENNReal.zero_rpow_of_pos hr]

end Pieces

end TauCeti
