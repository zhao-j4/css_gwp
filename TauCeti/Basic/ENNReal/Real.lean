/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.Real.Pointwise

/-!
Excerpt of the file `TauCeti/Basic/ENNReal/Real.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open scoped ENNReal

namespace ENNReal

end ENNReal

namespace TauCeti

variable {α β : Type*}

/-- For `0 ≤ q ≤ p`, `ENNReal.ofReal` adds `p - q` and `q` back up to `p`. -/
@[simp]
theorem ofReal_sub_add_ofReal {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    ENNReal.ofReal (p - q) + ENNReal.ofReal q = ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_add (sub_nonneg.2 hqp) hq, sub_add_cancel]

end TauCeti
