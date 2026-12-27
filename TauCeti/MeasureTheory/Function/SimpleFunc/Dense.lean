/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Algebra.Order.Ring.Star
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
Excerpt of the file `TauCeti/MeasureTheory/Function/SimpleFunc/Dense.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal

namespace MeasureTheory.SimpleFunc

variable {α β : Type*} [MeasurableSpace α] [PseudoEMetricSpace α] [OpensMeasurableSpace α]

variable [MeasurableSpace β]

end MeasureTheory.SimpleFunc

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace SimpleFunc

variable {𝕜 E : Type*} [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- The class in `Lᵖ`, `p < ∞`, of a simple function is integrable: a simple function in `Lᵖ`
has support of finite measure. -/
theorem integrable_toLp {p : ℝ≥0∞} {f : SimpleFunc α E} (hp : p ≠ ∞)
    (hf : MemLp f p μ) : Integrable (hf.toLp f) μ :=
  ((memLp_iff_integrable hp).1 hf).congr hf.coeFn_toLp.symm

/-- A simple function outside `Lᵖ` for one exponent `p` has infinite `L^q` norm for every
`0 < q < ∞`. -/
theorem eLpNorm_eq_top_of_not_memLp {p q : ℝ≥0∞} {f : SimpleFunc α E} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) (hf : ¬MemLp f p μ) : eLpNorm f q μ = ∞ := by
  by_contra h
  refine hf ?_
  rcases eq_or_ne p ∞ with rfl | hp
  · exact f.memLp_top μ
  exact (SimpleFunc.memLp_iff hp).2
    ((SimpleFunc.memLp_iff hq).1 ((memLp_iff_eLpNorm_of_ne_zero hq0).2 (Ne.lt_top h)))

end SimpleFunc

section ApproxOnNorm

open scoped Topology

variable {E : Type*} {p r : ℝ≥0∞}

/-- The simple approximants of `φ` based at `0` are bounded in norm by `2 ‖φ‖`. This is Mathlib's
`MeasureTheory.SimpleFunc.norm_approxOn_zero_le` in a seminormed group. -/
theorem SimpleFunc.eNorm_approxOn_zero_le [SeminormedAddGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ : α → E} (hφ : Measurable φ) {s : Set E} (h₀ : (0 : E) ∈ s)
    [SeparableSpace s] (x : α) (n : ℕ) :
    ‖SimpleFunc.approxOn φ hφ s 0 h₀ n x‖ₑ ≤ 2 * ‖φ x‖ₑ := by
  simpa [two_mul, eNorm_eq_nnNorm] using SimpleFunc.edist_approxOn_y0_le hφ h₀ x n

/-- For measurable `φ` and `p < ∞`, the `Lᵖ` norms of the simple approximants of `φ` converge to
that of `φ`, which may be infinite. In the limit they are at least `‖φ‖_p` by Fatou's lemma. For
`φ ∈ Lᵖ` and `p ≠ 0` they are at most `‖φ‖_p` by dominated convergence: the approximants converge
to `φ` pointwise and are bounded in norm by `2 ‖φ‖`. -/
theorem SimpleFunc.tendsto_eLpNorm_approxOn_range [SeminormedAddGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ : α → E} (hφ : Measurable φ)
    [SeparableSpace (range φ ∪ {0} : Set E)] (hp : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm (SimpleFunc.approxOn φ hφ (range φ ∪ {0}) 0 (by simp) n) p μ) atTop
      (𝓝 (eLpNorm φ p μ)) := by
  set g : ℕ → SimpleFunc α E := fun n ↦ SimpleFunc.approxOn φ hφ (range φ ∪ {0}) 0 (by simp) n
  have hg (x : α) : Tendsto (fun n ↦ g n x) atTop (𝓝 (φ x)) :=
    SimpleFunc.tendsto_approxOn hφ (by simp) (subset_closure (by simp))
  have hgm (n : ℕ) : AEStronglyMeasurable (g n) μ := (g n).aestronglyMeasurable
  have hφm : AEStronglyMeasurable φ μ := aestronglyMeasurable_of_tendsto_ae _ hgm (.of_forall hg)
  refine tendsto_of_le_liminf_of_limsup_le
    (Lp.eLpNorm_lim_le_liminf_eLpNorm hgm φ hφm (.of_forall hg)) ?_
  rcases eq_or_ne p 0 with rfl | hp0
  · exact limsup_le_of_le (h := .of_forall fun n ↦
      (eLpNorm_exponent_zero (hgm n)).trans_le zero_le)
  by_cases hφp : MemLp φ p μ
  swap
  · exact le_top.trans_eq
      (top_unique (not_lt.1 ((memLp_iff_eLpNorm_of_ne_zero hp0).not.1 hφp))).symm
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hle (n : ℕ) (x : α) : ‖g n x‖ₑ ≤ 2 * ‖φ x‖ₑ :=
    SimpleFunc.eNorm_approxOn_zero_le hφ (by simp) x n
  have h2 : (2 : ℝ≥0∞) ^ p.toReal ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp'.le ENNReal.ofNat_ne_top
  have hfin : ∫⁻ x, (2 * ‖φ x‖ₑ) ^ p.toReal ∂μ ≠ ∞ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le]
    rw [lintegral_const_mul' _ _ h2]
    exact ENNReal.mul_ne_top h2
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hφp.eLpNorm_lt_top).ne
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n x ↦ ‖g n x‖ₑ ^ p.toReal) (fun x ↦ (2 * ‖φ x‖ₑ) ^ p.toReal)
    (fun n ↦ (g n).measurable.eNorm.pow_const _)
    (fun n ↦ .of_forall fun x ↦ ENNReal.rpow_le_rpow (hle n x) hp'.le) hfin
    (.of_forall fun x ↦ (hg x).eNorm.ennrpow_const _)
  refine (Tendsto.limsup_eq ?_).le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hφm]
  exact (h.ennrpow_const (1 / p.toReal)).congr fun n ↦
    (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hgm n)).symm

/-- A function `f ∈ Lʳ`, `r < ∞`, is the limit in `Lʳ` of simple functions `gₙ ∈ Lʳ` whose `Lᵖ`
norms converge to that of `f` for every exponent `p` at once; this includes `p = ∞` and
`‖f‖_p = ∞`. The `gₙ` are the simple approximants of a strongly measurable representative `φ` of
`f` with `‖φ‖ ≤ ‖f‖_∞` everywhere. Their norms converge for `p < ∞` by
`MeasureTheory.SimpleFunc.tendsto_eLpNorm_approxOn_range`. For `p = ∞` they are at least
`‖f‖_∞` in the limit by Fatou's lemma, and at most `‖f‖_∞` because every value of `gₙ` is a value
of `φ` or `0`. -/
theorem MemLp.exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm [SeminormedAddCommGroup E]
    {f : α → E} (hf : MemLp f r μ) (hr : r ≠ ∞) :
    ∃ g : ℕ → SimpleFunc α E, (∀ n, MemLp (g n) r μ) ∧
      Tendsto (fun n ↦ eLpNorm (⇑(g n) - f) r μ) atTop (𝓝 0) ∧
      ∀ p : ℝ≥0∞, Tendsto (fun n ↦ eLpNorm (g n) p μ) atTop (𝓝 (eLpNorm f p μ)) := by
  borelize E
  have hfm := hf.aestronglyMeasurable
  set φ : α → E := {x | ‖hfm.mk f x‖ₑ ≤ eLpNormEssSup f μ}.indicator (hfm.mk f)
  have hφs : StronglyMeasurable φ := hfm.stronglyMeasurable_mk.indicator
    (measurableSet_le hfm.stronglyMeasurable_mk.eNorm measurable_const)
  have hfφ : f =ᵐ[μ] φ := by
    filter_upwards [hfm.ae_eq_mk, ae_le_eLpNormEssSup (f := f) (μ := μ)] with x h₁ h₂
    exact h₁.trans (indicator_of_mem
      (show ‖hfm.mk f x‖ₑ ≤ eLpNormEssSup f μ from h₁ ▸ h₂) _).symm
  have hφle (x : α) : ‖φ x‖ₑ ≤ eLpNormEssSup f μ := by
    simp only [φ, indicator_apply]
    split_ifs with hx
    exacts [hx, by simp]
  have hφ : Measurable φ := hφs.measurable
  have := hφs.separableSpace_range_union_singleton (b := 0)
  set g : ℕ → SimpleFunc α E := fun n ↦ SimpleFunc.approxOn φ hφ (range φ ∪ {0}) 0 (by simp) n
  have hφr : MemLp φ r μ := hf.ae_eq hfφ
  have hg (x : α) : Tendsto (fun n ↦ g n x) atTop (𝓝 (φ x)) :=
    SimpleFunc.tendsto_approxOn hφ (by simp) (subset_closure (by simp))
  -- Dominated convergence in `Lʳ`: `‖gₙ - φ‖ ≤ ‖φ‖`.
  have hgφ (n : ℕ) (x : α) : ‖g n x - φ x‖ₑ ≤ (1 : ℝ≥0) * ‖φ x‖ₑ := by
    have h : edist (g n x) (φ x) ≤ edist 0 (φ x) := SimpleFunc.edist_approxOn_le hφ _ x n
    rwa [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, zero_sub, eNorm_neg, ← one_mul ‖φ x‖ₑ,
      ← ENNReal.coe_one] at h
  have hsub : Tendsto (fun n ↦ eLpNorm (⇑(g n) - φ) r μ) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (f := fun n ↦ ⇑(g n)) (g := φ) hr
      (.of_forall fun n ↦ (g n).aestronglyMeasurable) hφr
      (.of_forall fun n ↦ .of_forall (hgφ n)) (.of_forall hg)
  refine ⟨g, fun n ↦ hφr.of_eNorm_le_mul (c := 2) (g n).aestronglyMeasurable (.of_forall fun x ↦
    SimpleFunc.eNorm_approxOn_zero_le hφ (by simp) x n), ?_, fun p ↦ ?_⟩
  · exact hsub.congr fun n ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hfφ.symm)
  rw [eLpNorm_congr_ae hfφ]
  rcases eq_or_ne p ∞ with rfl | hp
  swap
  · exact SimpleFunc.tendsto_eLpNorm_approxOn_range hφ hp
  refine tendsto_of_le_liminf_of_limsup_le (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ (g n).aestronglyMeasurable) φ hφs.aestronglyMeasurable (.of_forall hg))
    (limsup_le_of_le (h := .of_forall fun n ↦ ?_))
  rw [eLpNorm_exponent_top (g n).aestronglyMeasurable,
    eLpNorm_exponent_top hφs.aestronglyMeasurable, ← eLpNormEssSup_congr_ae hfφ]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
  rcases (SimpleFunc.approxOn_mem hφ _ n x : g n x ∈ range φ ∪ {0}) with ⟨y, hy⟩ | h0
  · exact hy ▸ hφle y
  · rw [mem_singleton_iff.1 h0, eNorm_zero]
    exact zero_le

end ApproxOnNorm

end MeasureTheory
