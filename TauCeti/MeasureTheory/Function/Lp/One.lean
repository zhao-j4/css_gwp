/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Excerpt of the file `TauCeti/MeasureTheory/Function/Lp/One.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E] [One E]

/-- The class of the constant function one, as an element of `L∞(μ)`. -/
instance inftyOne : One (Lp E ∞ μ) where
  one := (memLp_top_const (1 : E)).toLp fun _ => 1

/-- The representative of `1 : L∞(μ)` is almost everywhere the constant function one. -/
theorem coeFn_one : ((1 : Lp E ∞ μ) : α → E) =ᵐ[μ] 1 :=
  MemLp.coeFn_toLp (memLp_top_const (1 : E))

end MeasureTheory.Lp

namespace PositiveLinearMap

variable {α : Type*} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α}

end PositiveLinearMap
