/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Module.RCLike.Rpow

/-!
Excerpt of the file `TauCeti/MeasureTheory/Function/LpSeminorm/CompareExp.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

section Rpow

variable {α E F : Type*} {mα : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- If `‖u‖ ≤ ‖f‖ ^ r` almost everywhere with `r ≥ 0`, then `‖u‖_s ≤ ‖f‖_p ^ r` for the exponent
`1 / s = r / p`. For `r = 0` this reads `‖u‖_∞ ≤ 1`. -/
theorem eLpNorm_le_eLpNorm_rpow {f : α → E} {u : α → F} {p s : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (hu : AEStronglyMeasurable u μ)
    (hs : s⁻¹ = ENNReal.ofReal r * p⁻¹) (hle : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖f x‖ ^ r) :
    eLpNorm u s μ ≤ eLpNorm f p μ ^ r := by
  rcases hr.eq_or_lt with rfl | hr
  · have hs : s = ∞ := by simpa using hs
    subst hs
    rw [ENNReal.rpow_zero, eLpNorm_exponent_top hu]
    simpa using eLpNormEssSup_le_of_ae_bound (C := 1) (by simpa using hle)
  · by_cases hf : AEStronglyMeasurable f μ
    · calc eLpNorm u s μ ≤ eLpNorm (fun x => ‖f x‖ ^ r) s μ := eLpNorm_mono_ae_real hu hle
        _ = eLpNorm f (s * ENNReal.ofReal r) μ ^ r := eLpNorm_norm_rpow f hf hr
        _ = eLpNorm f p μ ^ r := by
          congr 2
          have h0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
          rw [← inv_inv s, hs, ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top),
            inv_inv, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top,
            one_mul]
    · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.top_rpow_of_pos hr]
      exact le_top

/-- If `‖g‖ ≤ ‖f‖ ^ (q - 1)` almost everywhere, then `‖g‖_{q'} ≤ ‖f‖_q ^ (q - 1)` for Hölder
conjugate exponents `q < ∞` and `q'`. -/
theorem eLpNorm_le_eLpNorm_rpow_toReal_sub_one {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q']
    (hq : q ≠ ∞) {f : α → E} {g : α → F} (hg : AEStronglyMeasurable g μ)
    (hle : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖ ^ (q.toReal - 1)) :
    eLpNorm g q' μ ≤ eLpNorm f q μ ^ (q.toReal - 1) := by
  have hr1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq hqq.one_le
  refine eLpNorm_le_eLpNorm_rpow (by linarith) hg ?_ hle
  rw [← ENNReal.HolderConjugate.sub_one_mul_inv q q' hq, ENNReal.ofReal_sub _ zero_le_one,
    ENNReal.ofReal_toReal hq, ENNReal.ofReal_one]

end Rpow

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

end MeasureTheory

end TauCeti

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  {μ : Measure α} {f : α → E} {p q : ℝ≥0∞}

/-- The restriction of `f` to a set `s` satisfies `‖1_s f‖_p ≤ μ(s) ^ (1 / p) ‖f‖_{L^∞(s)}`, on
any measure space, as long as `1_s f` is almost everywhere strongly measurable. The essential
supremum is taken over `s` only, for the measure `μ.restrict s`. -/
theorem eLpNorm_indicator_le_measure_rpow_mul_eLpNorm_top {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {f : α → ε} {s : Set α}
    (hf : AEStronglyMeasurable (s.indicator f) μ) (p : ℝ≥0∞) :
    eLpNorm (s.indicator f) p μ ≤ μ s ^ (1 / p.toReal) * eLpNorm f ∞ (μ.restrict s) := by
  set M := eLpNorm f ∞ (μ.restrict s)
  -- Compare `‖1_s f‖ₑ` with the constant `M` on a measurable hull of `s`.
  calc eLpNorm (s.indicator f) p μ
      ≤ eLpNorm ((toMeasurable μ s).indicator fun _ ↦ M) p μ := by
        refine eLpNorm_mono_eNorm_ae hf ?_
        filter_upwards [ae_imp_of_ae_restrict (ae_le_eLpNormEssSup (f := f) (μ := μ.restrict s))]
          with x hx
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem (subset_toMeasurable μ s hxs),
            eNorm_eq_self]
          exact (hx hxs).trans eLpNormEssSup_le_eLpNorm_top
        · simp [hxs]
    _ ≤ ‖M‖ₑ * μ (toMeasurable μ s) ^ (1 / p.toReal) :=
        eLpNorm_indicator_const_le _ p (measurableSet_toMeasurable μ s).nullMeasurableSet
    _ = μ s ^ (1 / p.toReal) * M := by
        rw [measure_toMeasurable, eNorm_eq_self, mul_comm]

section Extremal

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- **The extremal function of an `Lᵖ` function.** For Hölder conjugates `p < ∞` and `q` and
`u ∈ Lᵖ(μ)`, the function `|u| ^ (p - 2) u` has `L^q` seminorm at most `‖u‖_p ^ (p - 1)`. -/
theorem MemLp.eLpNorm_ofReal_rpow_sub_two_smul_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [p.HolderConjugate q] (hp : p ≠ ∞) {u : α → G} (hu : MemLp u p μ) :
    eLpNorm (fun x ↦ ((‖u x‖ ^ (p.toReal - 2) : ℝ) : 𝕜) • u x) q μ ≤
      eLpNorm u p μ ^ (p.toReal - 1) :=
  TauCeti.eLpNorm_le_eLpNorm_rpow_toReal_sub_one hp
    ((RCLike.continuous_ofReal.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable).smul
      hu.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ TauCeti.norm_ofReal_rpow_sub_two_smul_le p.toReal (u x))

variable (𝕜) in
/-- For Hölder conjugates `p < ∞` and `q` and `u ∈ Lᵖ(μ)`, the extremal function
`|u| ^ (p - 2) u` lies in `L^q(μ)`. -/
theorem MemLp.ofReal_rpow_sub_two_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [hpq : p.HolderConjugate q] (hp : p ≠ ∞) {u : α → G} (hu : MemLp u p μ) :
    MemLp (fun x ↦ ((‖u x‖ ^ (p.toReal - 2) : ℝ) : 𝕜) • u x) q μ := by
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hpq.one_le
  exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.HolderConjugate.ne_zero q p)).2
    ((hu.eLpNorm_ofReal_rpow_sub_two_smul_le 𝕜 hp).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) hu.eLpNorm_ne_top))

end Extremal

end MeasureTheory
