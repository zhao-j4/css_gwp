/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.MetricSpace.Pseudo.Defs

/-!
Excerpt of the file `TauCeti/MeasureTheory/Integral/RieszPotential/Basic.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

section WholeSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

section Definition

variable [ENorm F]

/-- The **Riesz potential** of order `α` of `f` with respect to `μ`, without normalising constant:
`I_α f (x) = ∫⁻ ‖x - y‖ ^ (α - n) ‖f y‖ dμ(y)`, where `n` is the dimension of `E`.

It is taken in `ℝ≥0∞`, so it is defined for every `f`, taking the value `∞` where the integral
diverges. It is meant for `0 < α < n`, where the kernel `‖·‖ ^ (α - n)` is locally integrable
for a Haar measure. -/
noncomputable def rieszPotential (μ : Measure E) (α : ℝ) (f : E → F) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ

variable {μ : Measure E} {α : ℝ} {f : E → F} {x : E}

theorem rieszPotential_def (μ : Measure E) (α : ℝ) (f : E → F) (x : E) :
    rieszPotential μ α f x = ∫⁻ y, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ := (rfl)

/-- If `‖f‖ₑ ≤ ‖g‖ₑ` almost everywhere, then `I_α f ≤ I_α g`. -/
theorem rieszPotential_mono_ae {F' : Type*} [ENorm F'] {g : E → F'}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) : rieszPotential μ α f x ≤ rieszPotential μ α g x :=
  lintegral_mono_ae (h.mono fun _ hy => mul_le_mul_right hy _)

/-- Functions whose norms agree almost everywhere have the same Riesz potential. -/
theorem rieszPotential_congr_ae {F' : Type*} [ENorm F'] {g : E → F'}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) : rieszPotential μ α f x = rieszPotential μ α g x :=
  le_antisymm (rieszPotential_mono_ae (h.mono fun _ hy => hy.le))
    (rieszPotential_mono_ae (h.mono fun _ hy => hy.ge))

/-- In dimension zero, the Riesz potential of positive order vanishes identically. -/
theorem rieszPotential_eq_zero_of_subsingleton [Subsingleton E] (μ : Measure E) {α : ℝ}
    (hα : 0 < α) (f : E → F) : rieszPotential μ α f = 0 := by
  funext x
  simp [rieszPotential_def, Subsingleton.elim (x - _) 0, finrank_zero_of_subsingleton,
    ENNReal.zero_rpow_of_pos hα]

end Definition

section Sublinear

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G] {μ : Measure E} {α : ℝ}
  {f g : E → G}

/-- The Riesz potential of the zero function is zero. -/
@[simp]
theorem rieszPotential_zero (μ : Measure E) (α : ℝ) (x : E) :
    rieszPotential μ α (0 : E → G) x = 0 := by
  simp [rieszPotential_def]

end Sublinear

variable [BorelSpace E] [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E} {α : ℝ}
  {f : E → F} {x : E}

/-- On the dyadic shell `r ≤ ‖x - y‖ < 2 r` the kernel `‖x - y‖ ^ (α - n)` is at most
`r ^ (α - n)`, and the shell lies in the ball `B(x, 2 r)`. -/
private theorem setLIntegral_shell_le (hα : α ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball x (2 * r) \ ball x r, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ := by
  calc ∫⁻ y in ball x (2 * r) \ ball x r, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ
      ≤ ∫⁻ y in ball x (2 * r) \ ball x r,
          ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ‖f y‖ₑ ∂μ := by
        refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy => ?_
        have hy' : r ≤ ‖x - y‖ := by
          simpa [mem_ball', dist_eq_norm, norm_sub_rev] using hy.2
        gcongr
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hr.trans_le hy')]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hr hy' (sub_nonpos.2 hα))
    _ = ENNReal.ofReal (r ^ (α - finrank ℝ E)) *
          ∫⁻ y in ball x (2 * r) \ ball x r, ‖f y‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact sdiff_subset

/-- The Riesz potential of a function whose norm is almost everywhere measurable is almost
everywhere measurable. -/
theorem aemeasurable_rieszPotential [FiniteDimensional ℝ E] [SFinite μ]
    (hf : AEMeasurable (fun y => ‖f y‖ₑ) μ) : AEMeasurable (rieszPotential μ α f) μ := by
  have hk : Measurable fun z : E × E => ‖z.1 - z.2‖ₑ ^ (α - finrank ℝ E) := by fun_prop
  rw [funext (rieszPotential_def μ α f)]
  exact (hk.aemeasurable.mul hf.comp_snd).lintegral_prod_right'

/-- **The dyadic shell decomposition** of the Riesz potential: for every radius `R > 0`,
`I_α f (x)` is at most the sum over `k ∈ ℤ` of `(R 2ᵏ) ^ (α - n)` times the integral of `‖f‖`
over the ball `B(x, 2 R 2ᵏ)`. -/
private theorem rieszPotential_le_tsum [Nontrivial E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] (hα : α ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    rieszPotential μ α f x ≤ ∑' k : ℤ, ENNReal.ofReal ((R * 2 ^ k) ^ (α - finrank ℝ E)) *
      ∫⁻ y in ball x (2 * (R * 2 ^ k)), ‖f y‖ₑ ∂μ := by
  have hnull : ({x}ᶜ : Set E) =ᵐ[μ] univ := by
    simp [ae_eq_univ, measure_singleton]
  calc rieszPotential μ α f x
      = ∫⁻ y in {x}ᶜ, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ := by
        rw [setLIntegral_congr hnull, setLIntegral_univ, rieszPotential_def]
    _ ≤ ∫⁻ y in ⋃ k : ℤ, ball x (2 * (R * 2 ^ k)) \ ball x (R * 2 ^ k),
          ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ :=
        lintegral_mono_set (by
          rw [← closedBall_zero, ← iUnion_ball_diff_ball_mul_zpow x hR one_lt_two]
          exact (iUnion_congr fun k => by
            rw [zpow_add_one₀ two_ne_zero, ← mul_assoc, mul_comm _ (2 : ℝ)]).subset)
    _ ≤ ∑' k : ℤ, ∫⁻ y in ball x (2 * (R * 2 ^ k)) \ ball x (R * 2 ^ k),
          ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ _ := tsum_le_tsum fun k => setLIntegral_shell_le hα (by positivity)

/-- If every ball integral of `‖f‖` around `x` vanishes, so does `I_α f (x)`. -/
private theorem rieszPotential_eq_zero_of_forall_setLIntegral_ball [Nontrivial E]
    [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] (hα : α ≤ finrank ℝ E)
    (h : ∀ r > 0, ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ = 0) : rieszPotential μ α f x = 0 := by
  refine le_antisymm ((rieszPotential_le_tsum hα one_pos).trans ?_) zero_le
  refine (tsum_eq_zero_iff.2 fun k => ?_).le
  rw [h _ (by positivity), mul_zero]

/-- The shells inside `B(x, R)`: a shell of radius `r` contributes at most a multiple of
`r ^ α M f (x)`. -/
private theorem ofReal_rpow_mul_setLIntegral_ball_le_maximalFunction [Nontrivial E]
    [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (2 ^ finrank ℝ E * r ^ α) * μ (ball 0 1) * maximalFunction μ f x := by
  calc ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ
      ≤ ENNReal.ofReal (r ^ (α - finrank ℝ E)) *
          (μ (ball x (2 * r)) * maximalFunction μ f x) := by
        gcongr
        exact setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne
    _ = ENNReal.ofReal (2 ^ finrank ℝ E * r ^ α) * μ (ball 0 1) * maximalFunction μ f x := by
        rw [Measure.addHaar_ball μ x (by positivity), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_natCast hr.ne', mul_pow]
        congr 3
        field_simp

/-- The shells outside `B(x, R)`: by Hölder's inequality a shell of radius `r` contributes at most
a multiple of `r ^ (α - n / p) ‖f‖_p`. -/
private theorem ofReal_rpow_mul_setLIntegral_ball_le_eLpNorm [Nontrivial E]
    [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] (hf : AEStronglyMeasurable f μ) {p : ℝ≥0}
    (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p)) * r ^ (α - finrank ℝ E / p)) *
        μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) * eLpNorm f p μ := by
  have hs : 0 ≤ 1 - 1 / (p : ℝ) :=
    sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast hp) p.coe_nonneg)
  have hHolder : ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ ≤
      eLpNorm f p μ * μ (ball x (2 * r)) ^ (1 - 1 / (p : ℝ)) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict (ball x (2 * r)))
      (p := 1) (q := p) (by exact_mod_cast hp) hf.restrict
    rw [eLpNorm_one_eq_lintegral_eNorm hf.restrict, Measure.restrict_apply_univ] at this
    simpa using this.trans (mul_le_mul_left (eLpNorm_restrict_le f _ _ _) _)
  calc ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ∫⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ
      ≤ ENNReal.ofReal (r ^ (α - finrank ℝ E)) *
          (eLpNorm f p μ * μ (ball x (2 * r)) ^ (1 - 1 / (p : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p)) * r ^ (α - finrank ℝ E / p)) *
          μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) * eLpNorm f p μ := by
        rw [Measure.addHaar_ball μ x (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hs,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hs]
        have hreal : r ^ (α - finrank ℝ E) * ((2 * r) ^ finrank ℝ E) ^ (1 - 1 / (p : ℝ)) =
            2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p)) * r ^ (α - finrank ℝ E / p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            Real.mul_rpow (by norm_num) hr.le, mul_left_comm, ← Real.rpow_add hr]
          congr 2
          field_simp
          ring
        rw [← hreal, ENNReal.ofReal_mul (by positivity)]
        ring

/-- The constant in front of `R ^ α M f (x)` in Hedberg's splitting: the sum of the shells inside
`B(x, R)`, a geometric series of ratio `2 ^ (-α)`. -/
private noncomputable def hedbergNearConst (μ : Measure E) (α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ finrank ℝ E) * μ (ball 0 1) *
    (ENNReal.ofReal (2 ^ α)⁻¹ * (1 - ENNReal.ofReal (2 ^ α)⁻¹)⁻¹)

/-- The constant in front of `R ^ (α - n / p) ‖f‖_p` in Hedberg's splitting: the sum of the shells
outside `B(x, R)`, a geometric series of ratio `2 ^ (α - n / p)`. -/
private noncomputable def hedbergFarConst (μ : Measure E) (α : ℝ) (p : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) * μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) *
    (1 - ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)))⁻¹

/-- **Hedberg's splitting**: for every radius `R > 0`, the shells inside `B(x, R)` contribute at
most a multiple of `R ^ α M f (x)` and those outside at most a multiple of
`R ^ (α - n / p) ‖f‖_p`. -/
private theorem rieszPotential_le_add [Nontrivial E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] (hα : α ≤ finrank ℝ E) (hf : AEStronglyMeasurable f μ) {p : ℝ≥0}
    (hp : 1 ≤ p) {R : ℝ} (hR : 0 < R) :
    rieszPotential μ α f x ≤
      hedbergNearConst μ α * ENNReal.ofReal (R ^ α) * maximalFunction μ f x +
        hedbergFarConst μ α p * ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * eLpNorm f p μ := by
  set g : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal ((R * 2 ^ k) ^ (α - finrank ℝ E)) *
    ∫⁻ y in ball x (2 * (R * 2 ^ k)), ‖f y‖ₑ ∂μ
  -- Both halves cross into `ℝ≥0∞` here: `c (R 2ᵏ) ^ s = c R ^ s (2 ^ s) ^ k`.
  have hpow (c s : ℝ) (hc : 0 ≤ c) (k : ℤ) : ENNReal.ofReal (c * (R * 2 ^ k) ^ s) =
      ENNReal.ofReal c * ENNReal.ofReal (R ^ s) * ENNReal.ofReal ((2 ^ s) ^ k) := by
    rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_intCast_mul (by norm_num),
      mul_comm (k : ℝ), Real.rpow_mul_intCast (by norm_num), ← mul_assoc,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc]
  have hnear (n : ℕ) : g (-(n + 1)) ≤
      ENNReal.ofReal (2 ^ finrank ℝ E) * μ (ball 0 1) * ENNReal.ofReal (R ^ α) *
        maximalFunction μ f x * ENNReal.ofReal (2 ^ α)⁻¹ ^ (n + 1) := by
    refine (ofReal_rpow_mul_setLIntegral_ball_le_maximalFunction (by positivity)).trans_eq ?_
    rw [hpow _ _ (by positivity), zpow_neg, ← inv_zpow, ← Nat.cast_add_one, zpow_natCast,
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (2 ^ α)⁻¹)]
    ring
  have hfar (n : ℕ) : g n ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) * μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) *
        ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * eLpNorm f p μ *
          ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)) ^ n := by
    refine (ofReal_rpow_mul_setLIntegral_ball_le_eLpNorm hf hp (by positivity)).trans_eq ?_
    rw [hpow _ _ (by positivity), zpow_natCast, ENNReal.ofReal_pow (by positivity)]
    ring
  calc rieszPotential μ α f x ≤ ∑' k : ℤ, g k := rieszPotential_le_tsum hα hR
    _ = ∑' n : ℕ, g n + ∑' n : ℕ, g (-(n + 1)) := by
        rw [← tsum_nat_add_neg_add_one CompleteLattice.summable, tsum_add]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) * (1 - 1 / p))) *
            μ (ball 0 1) ^ (1 - 1 / (p : ℝ)) * ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) *
              eLpNorm f p μ * ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)) ^ n +
          ∑' n : ℕ, ENNReal.ofReal (2 ^ finrank ℝ E) * μ (ball 0 1) * ENNReal.ofReal (R ^ α) *
            maximalFunction μ f x * ENNReal.ofReal (2 ^ α)⁻¹ ^ (n + 1) := by
        gcongr with n n
        exacts [hfar n, hnear n]
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.tsum_geometric_add_one, hedbergNearConst, hedbergFarConst, add_comm]
        ring

omit [BorelSpace E] in
private theorem hedbergNearConst_ne_top [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hα : 0 < α) : hedbergNearConst μ α ≠ ∞ := by
  have hρ : ENNReal.ofReal (2 ^ α)⁻¹ < 1 := ENNReal.ofReal_lt_one.2
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hα))
  rw [hedbergNearConst]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ).ne'))

omit [BorelSpace E] in
private theorem hedbergNearConst_ne_zero [μ.IsAddHaarMeasure] :
    hedbergNearConst μ α ≠ 0 := by
  rw [hedbergNearConst]
  refine mul_ne_zero (mul_ne_zero (by positivity) (measure_ball_pos μ 0 one_pos).ne')
    (mul_ne_zero (by positivity) (ENNReal.inv_ne_zero.2 ?_))
  exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

omit [BorelSpace E] in
private theorem hedbergFarConst_ne_top [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] {p : ℝ≥0}
    (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E) : hedbergFarConst μ α p ≠ ∞ := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans_le hp
  have hσ : ENNReal.ofReal (2 ^ (α - finrank ℝ E / p)) < 1 := by
    refine ENNReal.ofReal_lt_one.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_)
    rw [sub_neg, lt_div_iff₀ hp₀]
    exact hαp
  rw [hedbergFarConst]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne))
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hσ).ne')

/-- The constant of Hedberg's inequality: the sum of the constants of the two halves of the
splitting. -/
private noncomputable def hedbergConst (μ : Measure E) (α : ℝ) (p : ℝ≥0) : ℝ≥0∞ :=
  hedbergNearConst μ α + hedbergFarConst μ α p

omit [BorelSpace E] in
private theorem hedbergConst_ne_top [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] (hα : 0 < α)
    {p : ℝ≥0} (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E) : hedbergConst μ α p ≠ ∞ :=
  ENNReal.add_ne_top.2 ⟨hedbergNearConst_ne_top hα, hedbergFarConst_ne_top hp hαp⟩

omit [BorelSpace E] in
private theorem hedbergConst_ne_zero [μ.IsAddHaarMeasure] {p : ℝ≥0} : hedbergConst μ α p ≠ 0 :=
  fun h => hedbergNearConst_ne_zero (add_eq_zero.1 h).1

/-- Hedberg's inequality with the explicit constant of the splitting. -/
private theorem rieszPotential_le_hedbergConst [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hα : 0 < α) {p : ℝ≥0} (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E) (f : E → F) (x : E) :
    rieszPotential μ α f x ≤
      hedbergConst μ α p * maximalFunction μ f x ^ (1 - α * p / finrank ℝ E) *
        eLpNorm f p μ ^ (α * p / finrank ℝ E) := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans_le hp
  have hd : (0 : ℝ) < finrank ℝ E := (mul_pos hα hp₀).trans hαp
  have hθ₀ : 0 < α * p / finrank ℝ E := by positivity
  have hθ₁ : 0 < 1 - α * p / finrank ℝ E := sub_pos.2 ((div_lt_one hd).2 hαp)
  have : Nontrivial E := Module.finrank_pos_iff.1 (by exact_mod_cast hd)
  have hαd : α ≤ finrank ℝ E :=
    (le_mul_of_one_le_right hα.le (by exact_mod_cast hp)).trans hαp.le
  set θ := α * p / finrank ℝ E with hθ
  have hC : hedbergConst μ α p ≠ 0 := hedbergConst_ne_zero
  set M := maximalFunction μ f x with hM_def
  set N := eLpNorm f p μ
  -- If `M f (x) = 0`, every ball integral around `x` vanishes.
  rcases eq_or_ne M 0 with hM | hM
  · rw [rieszPotential_eq_zero_of_forall_setLIntegral_ball hαd fun r _ => le_antisymm
      ((setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne).trans_eq
        (by rw [← hM_def, hM, mul_zero])) zero_le]
    exact zero_le
  have hMθ : M ^ (1 - θ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hM h; linarith]
  rcases eq_or_ne N ∞ with hN | hN
  · rw [hN, ENNReal.top_rpow_of_pos hθ₀, ENNReal.mul_top (mul_ne_zero hC hMθ)]
    exact le_top
  have hf : AEStronglyMeasurable f μ := aestronglyMeasurable_of_eLpNorm_ne_top hN
  -- If `‖f‖_p = 0`, then `f = 0` almost everywhere.
  rcases eq_or_ne N 0 with hN₀ | hN₀
  · have hf₀ : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖(0 : E → ℝ≥0∞) y‖ₑ := by
      filter_upwards [(eLpNorm_eq_zero_iff (f := fun y => ‖f y‖ₑ) (p := p) (by positivity)).1
        (by rw [eLpNorm_eNorm _ hf]; exact hN₀)] with y hy
      simpa using hy
    rw [rieszPotential_congr_ae hf₀, rieszPotential_zero]
    exact zero_le
  rcases eq_or_ne M ∞ with hMt | hMt
  · rw [hMt, ENNReal.top_rpow_of_pos hθ₁, ENNReal.mul_top hC,
      ENNReal.top_mul (by
        rw [Ne, ENNReal.rpow_eq_zero_iff]
        rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hN₀ h; linarith])]
    exact le_top
  -- The main case: split at the radius `R = (N / M) ^ (p / n)`, which makes `R ^ α M` and
  -- `R ^ (α - n / p) N` both equal to `M ^ (1 - θ) N ^ θ`.
  have ha : 0 < M.toReal := ENNReal.toReal_pos hM hMt
  have hb : 0 < N.toReal := ENNReal.toReal_pos hN₀ hN
  have hval : ENNReal.ofReal ((N.toReal / M.toReal) ^ θ * M.toReal) = M ^ (1 - θ) * N ^ θ := by
    have : (N.toReal / M.toReal) ^ θ * M.toReal = M.toReal ^ (1 - θ) * N.toReal ^ θ := by
      rw [Real.div_rpow hb.le ha.le, Real.rpow_sub ha, Real.rpow_one]
      field_simp
    rw [this, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ha.le hθ₁.le,
      ← ENNReal.ofReal_rpow_of_nonneg hb.le hθ₀.le, ENNReal.ofReal_toReal hMt,
      ENNReal.ofReal_toReal hN]
  set R := (N.toReal / M.toReal) ^ ((p : ℝ) / finrank ℝ E) with hR
  have hR₀ : 0 < R := by positivity
  have hnear : ENNReal.ofReal (R ^ α) * M = M ^ (1 - θ) * N ^ θ := by
    rw [← hval, ← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal ha.le, hR, ← Real.rpow_mul (by positivity)]
    congr 3
    rw [hθ]
    ring
  have hfar : ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * N = M ^ (1 - θ) * N ^ θ := by
    rw [← hval, ← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal hb.le, hR, ← Real.rpow_mul (by positivity)]
    have hexp : (p : ℝ) / finrank ℝ E * (α - finrank ℝ E / p) = θ - 1 := by
      rw [hθ]
      field_simp
    rw [hexp, Real.rpow_sub_one (by positivity)]
    congr 1
    field_simp
  calc rieszPotential μ α f x
      ≤ hedbergNearConst μ α * ENNReal.ofReal (R ^ α) * M +
          hedbergFarConst μ α p * ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) * N :=
        rieszPotential_le_add hαd hf hp hR₀
    _ = hedbergConst μ α p * M ^ (1 - θ) * N ^ θ := by
        rw [mul_assoc (hedbergNearConst μ α), hnear, mul_assoc (hedbergFarConst μ α p), hfar,
          hedbergConst]
        ring

/-- The Hardy–Littlewood–Sobolev inequality at a single function `f`, for `n > 0`, given a
constant `K` for the strong-type `(p, p)` maximal inequality at `f`. -/
private theorem eLpNorm_rieszPotential_le_mul [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hα : 0 < α) {p q : ℝ≥0} (hp : 1 ≤ p) (hαp : α * p < finrank ℝ E)
    (hqp : (q : ℝ≥0∞) * ENNReal.ofReal (1 - α * p / finrank ℝ E) = p) (hq : q ≠ 0) {f : E → F}
    (hf : AEStronglyMeasurable f μ) {K : ℝ≥0∞}
    (hK : eLpNorm (maximalFunction μ f) p μ ≤ K * eLpNorm f p μ) :
    eLpNorm (rieszPotential μ α f) q μ ≤
      hedbergConst μ α p * K ^ (1 - α * p / finrank ℝ E) * eLpNorm f p μ := by
  have hd : (0 : ℝ) < finrank ℝ E :=
    (mul_pos hα (by exact_mod_cast zero_lt_one.trans_le hp)).trans hαp
  have hθ₀ : 0 < α * p / finrank ℝ E := by positivity
  have hθ₁ : 0 < 1 - α * p / finrank ℝ E := sub_pos.2 ((div_lt_one hd).2 hαp)
  set θ := α * p / finrank ℝ E with hθ
  set C₀ := hedbergConst μ α p with hC₀
  set N := eLpNorm f p μ with hN
  have hM : AEStronglyMeasurable (maximalFunction μ f) μ :=
    (measurable_maximalFunction μ f).aestronglyMeasurable
  calc eLpNorm (rieszPotential μ α f) q μ
      ≤ eLpNorm (fun x => C₀ * N ^ θ * ‖maximalFunction μ f x‖ₑ ^ (1 - θ)) q μ := by
        refine eLpNorm_mono_eNorm (aemeasurable_rieszPotential hf.eNorm).aestronglyMeasurable
          fun x => ?_
        simp only [eNorm_eq_self]
        refine (rieszPotential_le_hedbergConst hα hp hαp f x).trans_eq ?_
        rw [← hθ, ← hC₀, ← hN]
        ring
    _ = C₀ * N ^ θ * eLpNorm (maximalFunction μ f) p μ ^ (1 - θ) := by
        rw [eLpNorm_const_mul_ennreal_of_pos (by positivity), eLpNorm_eNorm_rpow _ hM hθ₁, hqp]
    _ ≤ C₀ * N ^ θ * (K * N) ^ (1 - θ) := by gcongr
    _ = C₀ * K ^ (1 - θ) * (N ^ θ * N ^ (1 - θ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₁.le]
        ring
    _ = C₀ * K ^ (1 - θ) * N := by
        rw [ENNReal.rpow_mul_rpow_one_sub _ hθ₀.le (by linarith)]

/-- **The Hardy–Littlewood–Sobolev inequality**: for `0 < α`, `1 < p` and
`1 / q = 1 / p - α / n`, the Riesz potential is bounded from `Lᵖ` to `L^q`,

`‖I_α f‖_q ≤ C ‖f‖_p`,

with `C` depending only on `μ`, `α` and `p`.

The bound has content only for `q ≠ 0`, equivalently `α p < n`. The hypothesis also admits
`q = 0` (the case `α p = n`, since `0⁻¹ = 0`), where the bound is degenerate: it is trivial when
`‖f‖_p = ∞`, and otherwise `f`, hence `I_α f`, is almost everywhere strongly measurable, so
`eLpNorm (I_α f) 0 = 0`. -/
theorem exists_eLpNorm_rieszPotential_le [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hα : 0 < α) {p q : ℝ≥0} (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : E → F, eLpNorm (rieszPotential μ α f) q μ ≤ C * eLpNorm f p μ := by
  -- At `q = 0` the left side vanishes once `‖f‖_p < ∞` makes `I_α f` measurable.
  rcases eq_or_ne q 0 with rfl | hq
  · refine ⟨1, fun f => ?_⟩
    rcases eq_or_ne (eLpNorm f p μ) ∞ with hN | hN
    · simp [hN]
    rw [ENNReal.coe_zero, eLpNorm_exponent_zero (aemeasurable_rieszPotential
      (aestronglyMeasurable_of_eLpNorm_ne_top hN).eNorm).aestronglyMeasurable]
    exact zero_le
  -- In dimension zero the potential vanishes.
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, fun f => ?_⟩
    simp [rieszPotential_eq_zero_of_subsingleton μ hα f]
  -- The exponents: `α p < n` and `q (1 - α p / n) = p`.
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast pos_iff_ne_zero.2 hq
  have hαp : α * p < finrank ℝ E := by
    have : α / finrank ℝ E < (p : ℝ)⁻¹ := by linarith [inv_pos.2 hq₀]
    calc α * p < (p : ℝ)⁻¹ * finrank ℝ E * p := by
          gcongr
          rwa [div_lt_iff₀ hd] at this
      _ = finrank ℝ E := by field_simp
  have hqp : (q : ℝ≥0∞) * ENNReal.ofReal (1 - α * p / finrank ℝ E) = p := by
    have h₁ : 1 - α * p / finrank ℝ E = p * (q : ℝ)⁻¹ := by
      rw [hpq]
      field_simp
    have : (q : ℝ) * (1 - α * p / finrank ℝ E) = p := by
      rw [h₁]
      field_simp
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), this,
      ENNReal.ofReal_coe_nnreal]
  -- The strong-type maximal inequality, with the constant `K` of
  -- `eLpNorm_maximalFunction_le` inferred by unification.
  have hp' : 1 < (p : ℝ≥0∞) := by exact_mod_cast hp
  obtain ⟨K, hK, hK_top⟩ : ∃ K : ℝ≥0∞, (∀ f : E → F, AEMeasurable (‖f ·‖ₑ) μ →
      eLpNorm (maximalFunction μ f) p μ ≤ K * eLpNorm f p μ) ∧ K ≠ ∞ :=
    ⟨_, fun _ hf => eLpNorm_maximalFunction_le μ hf hp' ENNReal.coe_ne_top, by finiteness⟩
  -- Enlarging `K` to `max K 1` keeps the bound and makes the constant nonzero.
  set K₁ := max K 1
  have hK₁ (f : E → F) (hf : AEMeasurable (‖f ·‖ₑ) μ) :
      eLpNorm (maximalFunction μ f) p μ ≤ K₁ * eLpNorm f p μ :=
    (hK f hf).trans (by gcongr; exact le_max_left _ _)
  have hK₁_top : K₁ ≠ ∞ := max_ne_top hK_top ENNReal.one_ne_top
  have hK₁₀ : K₁ ≠ 0 := (zero_lt_one.trans_le (le_max_right _ _)).ne'
  set C₀ := hedbergConst μ α p
  have hC : C₀ * K₁ ^ (1 - α * p / finrank ℝ E) ≠ ∞ :=
    ENNReal.mul_ne_top (hedbergConst_ne_top hα hp.le hαp)
      (ENNReal.rpow_ne_top_of_ne_zero hK₁₀ hK₁_top)
  refine ⟨(C₀ * K₁ ^ (1 - α * p / finrank ℝ E)).toNNReal, fun f => ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  rcases eq_or_ne (eLpNorm f p μ) ∞ with hN | hN
  · rw [hN, ENNReal.mul_top (mul_ne_zero hedbergConst_ne_zero
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hK₁₀) hK₁_top).ne')]
    exact le_top
  have hf := aestronglyMeasurable_of_eLpNorm_ne_top hN
  exact eLpNorm_rieszPotential_le_mul hα hp.le hαp hqp hq hf (hK₁ f hf.eNorm)

/-- **The bilinear Hardy–Littlewood–Sobolev inequality.** For `0 < α`, `1 < p`,
`1 / q = 1 / p - α / n` and `q'` the Hölder conjugate of `q`, there is `C`, depending only on `μ`,
`α` and `p`, such that for almost everywhere measurable `a, b : E → ℝ≥0∞`,

`∫∫ a(x) ‖x - y‖ ^ (α - n) b(y) dμ(y) dμ(x) ≤ C ‖a‖_{q'} ‖b‖_p`.

The integral over `y` is `a(x) I_α b (x)`, so this is Hölder's inequality followed by the
Hardy–Littlewood–Sobolev inequality `TauCeti.exists_eLpNorm_rieszPotential_le`. -/
theorem exists_lintegral_lintegral_mul_enorm_sub_rpow_mul_le [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hα : 0 < α) {p q q' : ℝ≥0} (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / finrank ℝ E) (hq : q'.HolderConjugate q) :
    ∃ C : ℝ≥0, ∀ a b : E → ℝ≥0∞, AEMeasurable a μ → AEMeasurable b μ →
      ∫⁻ x, ∫⁻ y, a x * ‖x - y‖ₑ ^ (α - finrank ℝ E) * b y ∂μ ∂μ ≤
        C * eLpNorm a q' μ * eLpNorm b p μ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_rieszPotential_le (F := ℝ≥0∞) μ hα hp hpq
  refine ⟨C, fun a b ha hb => ?_⟩
  set I := rieszPotential μ α b
  have hI : AEMeasurable I μ := aemeasurable_rieszPotential (by simpa using hb)
  -- For each `x`, the integral over `y` is `a x` times the Riesz potential of `b` at `x`.
  have hinner (x : E) : ∫⁻ y, a x * ‖x - y‖ₑ ^ (α - finrank ℝ E) * b y ∂μ = a x * I x := by
    have hk : AEMeasurable (fun y ↦ ‖x - y‖ₑ ^ (α - finrank ℝ E) * b y) μ :=
      (by fun_prop : Measurable fun y : E ↦ ‖x - y‖ₑ ^ (α - finrank ℝ E)).aemeasurable.mul hb
    simp_rw [mul_assoc]
    rw [lintegral_const_mul'' _ hk]
    simp only [I, rieszPotential_def, eNorm_eq_self]
  -- Hölder's inequality, then Hardy–Littlewood–Sobolev.
  simp_rw [hinner]
  calc ∫⁻ x, a x * I x ∂μ ≤ eLpNorm a q' μ * eLpNorm I q μ := by
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq.coe ha hI
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hq.ne_zero)
            ENNReal.coe_ne_top ha.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hq.symm.ne_zero)
            ENNReal.coe_ne_top hI.aestronglyMeasurable]
        simpa only [eNorm_eq_self, ENNReal.coe_toReal, Pi.mul_apply] using h
    _ ≤ eLpNorm a q' μ * (C * eLpNorm b p μ) := by
        gcongr
        exact hC b
    _ = _ := by ring

end WholeSpace

end TauCeti
