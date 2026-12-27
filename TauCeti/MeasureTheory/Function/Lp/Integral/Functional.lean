/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
Excerpt of the file `TauCeti/MeasureTheory/Function/Lp/Integral/Functional.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TauCeti

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {μ ν : Measure α} {p : ℝ≥0∞} {Φ : F → ℝ}

/-- Every Lebesgue seminorm, for any exponent `q` and any absolutely continuous measure, is norm
lower semicontinuous on `Lp`. The value `∞` is allowed, so `u ∈ Lp` need not lie in `L^q`. -/
theorem lowerSemicontinuous_eLpNorm_Lp [Fact (1 ≤ p)] (hν : ν ≪ μ) (q : ℝ≥0∞) :
    LowerSemicontinuous (fun u : Lp F p μ ↦ eLpNorm u q ν) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  refine isSeqClosed_iff_isClosed.mp fun u v hu huv => ?_
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  calc eLpNorm v q ν ≤ liminf (fun n ↦ eLpNorm (u (s n)) q ν) atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ (Lp.aestronglyMeasurable _).mono_ac hν) _
          ((Lp.aestronglyMeasurable _).mono_ac hν) (hν.ae_le hs)
    _ ≤ c := liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ hu (s n))

variable [NormedSpace ℝ F]

end TauCeti

namespace MeasureTheory.AEStronglyMeasurable

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
  {μ ν : Measure α} {ρ : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Lebesgue seminorms, for any exponent `q` and any measure `ν ≪ μ`, of an almost everywhere
strongly measurable family of `Lp` functions form an almost everywhere measurable function of the
parameter. -/
theorem aemeasurable_eLpNorm_Lp {G : β → Lp F p μ} (hG : AEStronglyMeasurable G ρ)
    (hν : ν ≪ μ) (q : ℝ≥0∞) : AEMeasurable (fun b ↦ eLpNorm (G b) q ν) ρ := by
  borelize ↥(Lp F p μ)
  exact (TauCeti.lowerSemicontinuous_eLpNorm_Lp hν q).measurable.comp_aemeasurable
    hG.aemeasurable

end MeasureTheory.AEStronglyMeasurable

namespace TauCeti

variable {α β F ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
  {μ : Measure α} {ρ : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end TauCeti
