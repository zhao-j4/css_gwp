/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Integral

/-!
Excerpt of the file `TauCeti/MeasureTheory/Integral/Average.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

namespace MeasureTheory

end MeasureTheory

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal

section LAverage

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The lower average of the extended norm is subadditive. Only the norm of the first summand need
be measurable. -/
theorem laverage_enorm_add_le {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    {g h : X → G} (hg : AEMeasurable (fun x => ‖g x‖ₑ) μ) :
    ⨍⁻ x, ‖(g + h) x‖ₑ ∂μ ≤ ⨍⁻ x, ‖g x‖ₑ ∂μ + ⨍⁻ x, ‖h x‖ₑ ∂μ := by
  rw [laverage_eq, laverage_eq, laverage_eq, ← ENNReal.add_div, ← lintegral_add_left' hg]
  gcongr with x
  exact eNorm_add_le (g x) (h x)

end LAverage

end TauCeti

namespace ConvexOn

open MeasureTheory Set Filter Topology

end ConvexOn
