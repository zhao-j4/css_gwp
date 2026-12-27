/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Basic.ENNReal.Inv

/-!
Excerpt of the file `TauCeti/Data/ENNReal/Inv.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- An exponent `r ≠ 0` with `1 / r ≤ 1 / 2` satisfies `2 ≤ r`. Along a Strichartz admissible
pair this is the fact that the space exponent `r` lies on the `L^r` side of `L²`. -/
theorem two_le_of_toReal_inv_le {r : ℝ≥0∞} (hr : r ≠ 0) (h : (r⁻¹).toReal ≤ 2⁻¹) : 2 ≤ r := by
  rw [← ENNReal.inv_le_inv, ← ofReal_toReal (inv_ne_top.2 hr),
    ← ofReal_toReal (a := 2⁻¹) (by simp)]
  exact ofReal_le_ofReal (h.trans_eq (by simp))

end ENNReal

namespace TauCeti

end TauCeti
