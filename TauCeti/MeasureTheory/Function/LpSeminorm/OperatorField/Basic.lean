/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
Excerpt of the file `TauCeti/MeasureTheory/Function/LpSeminorm/OperatorField/Basic.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {S 𝕜 E F : Type*} [MeasurableSpace S] {μ : Measure S}
  [DenselyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Up to a factor `c < 1`, the norm of a vector-valued function `k` is read by a strongly
measurable field of functionals of norm at most one, and pairing with this field is a linear map to
scalar functions that does not increase any `Lʳ` norm. -/
theorem AEEqFun.exists_linearMap_eLpNorm_le (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (k : S →ₘ[μ] Y) {c : ℝ} (hc : c < 1) :
    ∃ Γ : (S →ₘ[μ] Y) →ₗ[𝕜] (S →ₘ[μ] 𝕜), (∀ g r, eLpNorm (Γ g) r μ ≤ eLpNorm g r μ) ∧
      ∀ᵐ t ∂μ, c * ‖k t‖ ≤ ‖Γ k t‖ := by
  obtain ⟨y, hy, -, hy1, hyk⟩ := AEStronglyMeasurable.exists_stronglyMeasurable_almost_norming
    ((NormedSpace.inclusionInDoubleDualLi 𝕜).continuous.comp_aestronglyMeasurable
      k.aestronglyMeasurable) hc
  have hm (g : S →ₘ[μ] Y) : AEStronglyMeasurable (fun t ↦ y t (g t)) μ :=
    (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 Y)).aestronglyMeasurable_comp₂ hy.aestronglyMeasurable
      g.aestronglyMeasurable
  refine ⟨{ toFun g := AEEqFun.mk _ (hm g)
            map_add' g₁ g₂ := AEEqFun.ext ?_
            map_smul' a g := AEEqFun.ext ?_ }, fun g r ↦ ?_, ?_⟩
  · filter_upwards [AEEqFun.coeFn_mk _ (hm (g₁ + g₂)), AEEqFun.coeFn_add g₁ g₂,
      AEEqFun.coeFn_add (AEEqFun.mk _ (hm g₁)) (AEEqFun.mk _ (hm g₂)),
      AEEqFun.coeFn_mk _ (hm g₁), AEEqFun.coeFn_mk _ (hm g₂)] with t h h₁₂ h' h₁ h₂
    rw [h, h', Pi.add_apply, h₁, h₂, h₁₂, Pi.add_apply, map_add]
  · filter_upwards [AEEqFun.coeFn_mk _ (hm (a • g)), AEEqFun.coeFn_smul a g,
      AEEqFun.coeFn_smul a (AEEqFun.mk _ (hm g)), AEEqFun.coeFn_mk _ (hm g)] with t h ha h' hg
    rw [RingHom.id_apply, h, h', Pi.smul_apply, hg, ha, Pi.smul_apply, map_smul]
  · rw [LinearMap.coe_mk, AddHom.coe_mk, eLpNorm_congr_ae (AEEqFun.coeFn_mk _ (hm g))]
    exact eLpNorm_mono (hm g) fun t ↦ ((y t).le_of_opNorm_le (hy1 t) (g t)).trans_eq (one_mul _)
  · filter_upwards [hyk, AEEqFun.coeFn_mk _ (hm k)] with t ht hk
    rw [LinearMap.coe_mk, AddHom.coe_mk, hk, ← NormedSpace.dual_def 𝕜 Y,
      ← (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map (k t)]
    exact ht

end MeasureTheory
