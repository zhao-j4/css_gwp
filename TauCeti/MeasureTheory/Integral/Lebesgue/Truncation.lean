/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
Excerpt of the file `TauCeti/MeasureTheory/Integral/Lebesgue/Truncation.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

namespace TauCeti

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The region of `ℝ × α` above the graph of the height `c * t ^ γ` is measurable. -/
theorem measurableSet_ofReal_mul_rpow_lt {f : α → ℝ≥0∞} (hf : Measurable f) (c γ : ℝ) :
    MeasurableSet {z : ℝ × α | ENNReal.ofReal (c * z.1 ^ γ) < f z.2} :=
  measurableSet_lt ((measurable_fst.pow_const γ).const_mul c).ennreal_ofReal
    (hf.comp measurable_snd)

/-- The region of `ℝ × α` up to the graph of the height `c * t ^ γ` is measurable. -/
theorem measurableSet_le_ofReal_mul_rpow {f : α → ℝ≥0∞} (hf : Measurable f) (c γ : ℝ) :
    MeasurableSet {z : ℝ × α | f z.2 ≤ ENNReal.ofReal (c * z.1 ^ γ)} :=
  measurableSet_le (hf.comp measurable_snd)
    ((measurable_fst.pow_const γ).const_mul c).ennreal_ofReal

/-- A power weight `t ^ s` times a power of the truncated integrals `∫⁻ x in {x | R t x}, f x ^ pᵢ`
is measurable in `t` when the truncating relation is jointly measurable. -/
theorem measurable_ofReal_rpow_mul_setLIntegral_rpow [SFinite μ] {f : α → ℝ≥0∞}
    {R : ℝ → α → Prop} (hR : MeasurableSet {z : ℝ × α | R z.1 z.2}) (hf : AEMeasurable f μ)
    (s pᵢ r : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (t ^ s) * (∫⁻ x in {x | R t x}, f x ^ pᵢ ∂μ) ^ r :=
  (measurable_id.pow_const s).ennreal_ofReal.mul
    ((measurable_setLIntegral_of_measurableSet hR (hf.pow_const pᵢ)).pow_const r)

end TauCeti
