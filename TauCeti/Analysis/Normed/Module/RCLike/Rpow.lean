/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Excerpt of the file `TauCeti/Analysis/Normed/Module/RCLike/Rpow.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The extremal vector `‖x‖ ^ (r - 2) • x` of the `Lʳ` norm has norm at most `‖x‖ ^ (r - 1)`. -/
theorem norm_ofReal_rpow_sub_two_smul_le (r : ℝ) (x : E) :
    ‖((‖x‖ ^ (r - 2) : ℝ) : 𝕜) • x‖ ≤ ‖x‖ ^ (r - 1) := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  -- `x ^ y * x ^ z ≤ x ^ (y + z)` holds for every `x ≥ 0`, including `‖x‖ = 0`.
  have h := Real.le_rpow_add (norm_nonneg x) (r - 2) 1
  rwa [Real.rpow_one, show r - 2 + 1 = r - 1 by ring] at h

end TauCeti
