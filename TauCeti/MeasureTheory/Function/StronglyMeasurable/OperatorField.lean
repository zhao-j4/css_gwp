/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import TauCeti.Analysis.Normed.Operator.Norming

/-!
Excerpt of the file `TauCeti/MeasureTheory/Function/StronglyMeasurable/OperatorField.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open MeasureTheory Set TopologicalSpace

variable {S 𝕜 E F : Type*} [MeasurableSpace S] {μ : Measure S}
  [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace MeasureTheory

section Norming

variable {S 𝕜 E F : Type*} [MeasurableSpace S] {μ : Measure S}
  [DenselyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Measurable almost norming vectors.** For a strongly measurable operator field
`G : S → E →L[𝕜] F` and `c < 1`, there is a strongly measurable, countably valued `x : S → E`
with `‖x s‖ ≤ 1` and `c ‖G s‖ ≤ ‖G s (x s)‖` for every `s`. -/
theorem StronglyMeasurable.exists_stronglyMeasurable_almost_norming {G : S → E →L[𝕜] F}
    (hG : StronglyMeasurable G) {c : ℝ} (hc : c < 1) :
    ∃ x : S → E, StronglyMeasurable x ∧ (range x).Countable ∧ (∀ s, ‖x s‖ ≤ 1) ∧
      ∀ s, c * ‖G s‖ ≤ ‖G s (x s)‖ := by
  classical
  -- A countable set `range w` of unit-ball vectors norms every operator in the range of `G`.
  obtain ⟨t, htc, htne, ht1, hnorm⟩ := hG.isSeparable_range.exists_countable_norming
  obtain ⟨w, rfl⟩ := htc.exists_eq_range htne
  have hex : ∀ s, ∃ n, c * ‖G s‖ ≤ ‖G s (w n)‖ := by
    intro s
    rcases (norm_nonneg (G s)).eq_or_lt with h0 | hGs
    · exact ⟨0, by simp [← h0]⟩
    have hlt : c * ‖G s‖ < sSup ((fun x ↦ ‖G s x‖) '' range w) := by
      rw [← hnorm _ (mem_range_self s)]
      nlinarith
    obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (htne.image _) hlt
    exact ⟨n, hn.le⟩
  have hN : Measurable fun s ↦ Nat.find (hex s) :=
    measurable_find hex fun n ↦ _root_.measurableSet_le (measurable_const.mul hG.norm.measurable)
      ((continuous_eval_const (w n)).comp_stronglyMeasurable hG).norm.measurable
  -- Choose `x s = w n` for the least `n` with `c ‖G s‖ ≤ ‖G s (w n)‖`.
  exact ⟨fun s ↦ w (Nat.find (hex s)), (StronglyMeasurable.of_discrete (f := w)).comp_measurable hN,
    (countable_range w).mono (by rintro _ ⟨s, rfl⟩; exact mem_range_self _),
    fun s ↦ ht1 _ (mem_range_self _), fun s ↦ Nat.find_spec (hex s)⟩

/-- **Measurable almost norming vectors, almost everywhere version.** For an almost everywhere
strongly measurable operator field `G : S → E →L[𝕜] F` and `c < 1`, there is a strongly
measurable, countably valued `x : S → E` with `‖x s‖ ≤ 1` for every `s` and
`c ‖G s‖ ≤ ‖G s (x s)‖` for almost every `s`. -/
theorem AEStronglyMeasurable.exists_stronglyMeasurable_almost_norming {G : S → E →L[𝕜] F}
    (hG : AEStronglyMeasurable G μ) {c : ℝ} (hc : c < 1) :
    ∃ x : S → E, StronglyMeasurable x ∧ (range x).Countable ∧ (∀ s, ‖x s‖ ≤ 1) ∧
      ∀ᵐ s ∂μ, c * ‖G s‖ ≤ ‖G s (x s)‖ := by
  obtain ⟨x, hx, hxc, hx1, hxG⟩ :=
    hG.stronglyMeasurable_mk.exists_stronglyMeasurable_almost_norming hc
  exact ⟨x, hx, hxc, hx1, hG.ae_eq_mk.mono fun s hs ↦ by rw [hs]; exact hxG s⟩

end Norming

end MeasureTheory
