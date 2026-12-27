/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Algebra.Order.Ring.Star
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
Excerpt of the file `TauCeti/MeasureTheory/Function/Lp/Operator/Extension.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

noncomputable section

namespace MeasureTheory

open scoped ENNReal NNReal

end MeasureTheory

namespace LinearMap

open MeasureTheory
open scoped ENNReal NNReal

end LinearMap

/-! ### Extending an operator composed with multiplication

For a bounded operator `T : L^q → L^{q'}` and an unbounded scalar function `b`, the expression
`b T f - T (b f)`, as in a commutator `[b, T]`, is defined a priori only for `f ∈ L^q` with
`b f ∈ L^q`. An `Lᵖ → L^{p'}` bound for it on the dense set of such `f ∈ Lᵖ` extends it uniquely
to a bounded operator from `Lᵖ` to `L^{p'}`
(`ContinuousLinearMap.exists_continuousLinearMap_apply_ae_eq_smul_sub`). -/

namespace ContinuousLinearMap

open MeasureTheory
open scoped ENNReal NNReal

variable {α 𝕜 E F : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {p p' q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]

end ContinuousLinearMap

/-! ### Bounds from simple functions -/

namespace ContinuousLinearMap

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {α β 𝕜 E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p q r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)]

/-- An operator norm bound `‖T‖ ≤ M` for `T : Lʳ → Lˢ` is the bound `‖T f‖_s ≤ M ‖f‖_r` in
`eLpNorm` form. -/
theorem eLpNorm_apply_le_of_norm_le (T : Lp E r μ →L[𝕜] Lp F s ν) {M : ℝ≥0} (hT : ‖T‖ ≤ M)
    (f : Lp E r μ) : eLpNorm (T f) s ν ≤ M * eLpNorm f r μ := by
  rw [← Lp.eNorm_def, ← Lp.eNorm_def]
  refine T.le_of_opENorm_le ?_ f
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hT

end ContinuousLinearMap

namespace Continuous

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {α β E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup E] [NormedAddCommGroup F] {p q r s : ℝ≥0∞}
  [Fact (1 ≤ r)] [Fact (1 ≤ s)]

/-- A bound `‖T g‖_q ≤ C ‖g‖_p` for a continuous map `T : Lʳ → Lˢ`, `r < ∞`, on simple functions
`g ∈ Lʳ` passes to every `f ∈ Lʳ`, for any exponents `p` and `q` and any constant `C`. The map
need not be linear. -/
theorem eLpNorm_apply_le_of_forall_simpleFunc {T : Lp E r μ → Lp F s ν} (hT : Continuous T)
    (hr : r ≠ ∞) {C : ℝ≥0∞}
    (h : ∀ (g : SimpleFunc α E) (hg : MemLp g r μ), eLpNorm (T (hg.toLp g)) q ν ≤
      C * eLpNorm g p μ)
    (f : Lp E r μ) : eLpNorm (T f) q ν ≤ C * eLpNorm f p μ := by
  -- Simple `gₙ` converge to `f` in `Lʳ` with `‖gₙ‖_p → ‖f‖_p`. Their images converge to `T f` in
  -- `Lˢ`, so almost everywhere along a subsequence, and Fatou's lemma bounds `‖T f‖_q`.
  obtain ⟨g, hgr, hgf, hgp⟩ :=
    (Lp.memLp f).exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm hr
  have hTf : Tendsto (fun n ↦ T ((hgr n).toLp (g n))) atTop (𝓝 (T f)) :=
    (hT.tendsto f).comp ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (hgf.congr fun n ↦
      eLpNorm_congr_ae ((hgr n).coeFn_toLp.sub .rfl).symm))
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hTf).exists_seq_tendsto_ae
  have hle : eLpNorm (T f) q ν ≤ atTop.liminf fun k ↦ C * eLpNorm (g (ns k)) p μ :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
      (Lp.aestronglyMeasurable _) hae).trans (liminf_le_liminf (.of_forall fun k ↦ h _ _))
  by_cases hC : eLpNorm f p μ ≠ 0 ∨ C ≠ ∞
  · exact hle.trans_eq (ENNReal.Tendsto.const_mul ((hgp p).comp hns.tendsto_atTop) hC).liminf_eq
  -- Otherwise `C = ∞` and `‖f‖_p = 0`, where multiplication by `C` is not continuous.
  obtain ⟨h0, rfl⟩ : eLpNorm f p μ = 0 ∧ C = ∞ := by simpa [not_or] using hC
  rw [h0, mul_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · -- For `p = 0` every `‖gₙ‖_p` vanishes.
    have hg0 (k : ℕ) : ∞ * eLpNorm (g (ns k)) 0 μ = 0 := by
      rw [eLpNorm_exponent_zero (g (ns k)).aestronglyMeasurable, mul_zero]
    simpa only [hg0, liminf_const] using hle
  · -- For `p ≠ 0` the function `f` vanishes, and the bound is the one for the simple function `0`.
    have hg : MemLp (⇑(0 : SimpleFunc α E)) r μ := by simp
    have hf0 : f = hg.toLp _ :=
      Lp.ext (((eLpNorm_eq_zero_iff hp0).1 h0).trans hg.coeFn_toLp.symm)
    exact (congrArg (fun f ↦ eLpNorm (T f) q ν) hf0).trans_le ((h 0 hg).trans (by simp))

end Continuous

namespace MeasureTheory.MemLp

open Filter
open scoped ENNReal Topology

variable {α β E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [SeminormedAddCommGroup E] [SeminormedAddGroup F] {p q r : ℝ≥0∞}

end MeasureTheory.MemLp
