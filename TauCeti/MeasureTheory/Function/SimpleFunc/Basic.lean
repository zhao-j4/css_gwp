/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
Excerpt of the file `TauCeti/MeasureTheory/Function/SimpleFunc/Basic.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open scoped ENNReal

namespace MeasureTheory.SimpleFunc

variable {α β M : Type*} [MeasurableSpace α] [AddCommMonoid M]

/-- The value of `u.map ψ` at `x` is the sum, over the range of `u`, of the constants `ψ c`
restricted to the fibres `u ⁻¹' {c}` and evaluated at `x`. -/
theorem map_apply_eq_sum_restrict_const (u : SimpleFunc α β) (ψ : β → M) (x : α) :
    u.map ψ x = ∑ c ∈ u.range, (const α (ψ c)).restrict (u ⁻¹' {c}) x := by
  rw [Finset.sum_eq_single (u x)]
  · simp [restrict_apply _ (u.measurableSet_fiber _)]
  · intro c _ hc
    simp [restrict_apply _ (u.measurableSet_fiber c), Ne.symm hc]
  · exact fun h => absurd (u.mem_range_self x) h

/-- A simple function mapped by `ψ` is the sum, over its range, of the constants `ψ c`
restricted to the fibres `u ⁻¹' {c}`. -/
theorem map_eq_sum_restrict_const (u : SimpleFunc α β) (ψ : β → M) :
    u.map ψ = ∑ c ∈ u.range, (const α (ψ c)).restrict (u ⁻¹' {c}) := by
  ext x
  rw [map_apply_eq_sum_restrict_const, sum_apply]

/-- A simple function `f` is the image of the scalar simple function `‖f‖` under multiplication by
its direction `f / ‖f‖`, a linear map from scalar simple functions that does not increase pointwise
norms. -/
theorem exists_linearMap_norm_apply_le (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (f : SimpleFunc α X) :
    ∃ Ψ : SimpleFunc α 𝕜 →ₗ[𝕜] SimpleFunc α X, (∀ φ x, ‖Ψ φ x‖ ≤ ‖φ x‖) ∧
      Ψ (f.map fun v ↦ (‖v‖ : 𝕜)) = f := by
  let u : SimpleFunc α X := f.map fun v ↦ (‖v‖ : 𝕜)⁻¹ • v
  refine ⟨{ toFun φ := (φ.pair u).map fun z ↦ z.1 • z.2
            map_add' φ ψ := by ext x; simp [add_smul]
            map_smul' a φ := by ext x; simp [smul_smul] }, fun φ x ↦ ?_, ?_⟩
  · -- The direction `f / ‖f‖` has norm at most one.
    have hu : ‖u x‖ ≤ 1 := by
      rcases eq_or_ne (f x) 0 with h | h
      · simp [u, h]
      · simp [u, norm_smul, h]
    simpa [norm_smul] using mul_le_of_le_one_right (norm_nonneg (φ x)) hu
  · ext x
    rcases eq_or_ne (f x) 0 with h | h
    · simp [u, h]
    · simp [u, smul_inv_smul₀ (RCLike.ofReal_ne_zero (K := 𝕜).2 (norm_ne_zero_iff.2 h))]

end MeasureTheory.SimpleFunc

namespace MeasureTheory.StronglyMeasurable

variable {α β : Type*} [MeasurableSpace α] [TopologicalSpace β] [T2Space β]
  {f : α → β}

end MeasureTheory.StronglyMeasurable
