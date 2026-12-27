/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Analysis.SpecialFunctions.Pow.PowSign
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
Excerpt of the file `TauCeti/MeasureTheory/Function/LpSeminorm/PowSign.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open scoped ENNReal

namespace MeasureTheory.SimpleFunc

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {mα : MeasurableSpace α}
  {μ : Measure α}

/-- The member `u_w = sgn(u) |u| ^ w` of the analytic family through `u` has `Lᵗ` norm at most
one, where `1 / t = re w / s`, whenever `u` has `Lˢ` norm at most one. -/
theorem eLpNorm_map_powSign_le_one (u : SimpleFunc α E) {s t : ℝ≥0∞} {w : ℂ} (hw : 0 ≤ w.re)
    (ht : t⁻¹ = ENNReal.ofReal w.re * s⁻¹) (hu : eLpNorm u s μ ≤ 1) :
    eLpNorm (u.map (TauCeti.powSign w)) t μ ≤ 1 :=
  (TauCeti.eLpNorm_le_eLpNorm_rpow hw (u.map _).aestronglyMeasurable ht
    (ae_of_all _ fun x => by simpa using TauCeti.norm_powSign_le w (u x))).trans
    (ENNReal.rpow_le_one hu hw)

end MeasureTheory.SimpleFunc
