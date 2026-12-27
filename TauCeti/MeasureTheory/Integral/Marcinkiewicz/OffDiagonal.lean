/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Lebesgue.Truncation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
Excerpt of the file `TauCeti/MeasureTheory/Integral/Marcinkiewicz/OffDiagonal.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α → ℝ≥0∞} {u : β → ℝ≥0∞} {p p₀ p₁ q q₀ q₁ γ c : ℝ} {A₀ A₁ : ℝ≥0∞}

/-- The exponent relations of the interpolation force `γ ≠ 0`, and they place the target exponent
`q` strictly between `q₀` and `q₁`, so that `0 < q`. -/
private theorem ne_zero_and_pos_of_div_eq (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hγ₀ : (q - q₀) / γ = q₀ * (p - p₀) / p₀)
    (hγ₁ : (q - q₁) / γ = q₁ * (p - p₁) / p₁) :
    γ ≠ 0 ∧ 0 < q ∧ q - q₀ ≠ 0 ∧ q - q₁ ≠ 0 := by
  have hp₁ : 0 < p₁ := by linarith
  have hq₀ : 0 < q₀ := hp₀.trans_le hpq₀
  have hq₁ : 0 < q₁ := hp₁.trans_le hpq₁
  have hX : 0 < (q - q₀) / γ := by rw [hγ₀]; exact div_pos (mul_pos hq₀ (by linarith)) hp₀
  have hY : (q - q₁) / γ < 0 := by
    rw [hγ₁]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq₁ (by linarith)) hp₁
  have hγ : γ ≠ 0 := by rintro rfl; simp at hX
  have e₀ : q - q₀ = (q - q₀) / γ * γ := (div_mul_cancel₀ _ hγ).symm
  have e₁ : q - q₁ = (q - q₁) / γ * γ := (div_mul_cancel₀ _ hγ).symm
  refine ⟨hγ, ?_, fun h => by simp [h] at hX, fun h => by simp [h] at hY⟩
  rcases hγ.lt_or_gt with hγ | hγ
  · nlinarith [mul_pos_of_neg_of_neg hY hγ]
  · nlinarith [mul_pos hX hγ]

/-- The off-diagonal interpolation estimate for a measurable `f` and an s-finite `μ`. Minkowski's
integral inequality needs `μ` to be s-finite, and the measurability of `f` makes the truncation
sets `{(t, x) | f x > c t ^ γ}` and `{(t, x) | f x ≤ c t ^ γ}` measurable in `ℝ × α`; both
hypotheses are removed below. -/
private theorem lintegral_rpow_le_of_meas_ofReal_lt_le_rpow_of_measurable_of_sFinite [SFinite μ]
    (hf : Measurable f) (hu : AEMeasurable u ν) (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hγ₀ : (q - q₀) / γ = q₀ * (p - p₀) / p₀)
    (hγ₁ : (q - q₁) / γ = q₁ * (p - p₁) / p₁) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → ν {y | ENNReal.ofReal t < u y} ≤
      A₀ * ENNReal.ofReal (t ^ (-q₀)) *
          (∫⁻ x in {x | ENNReal.ofReal (c * t ^ γ) < f x}, f x ^ p₀ ∂μ) ^ (q₀ / p₀) +
        A₁ * ENNReal.ofReal (t ^ (-q₁)) *
          (∫⁻ x in {x | f x ≤ ENNReal.ofReal (c * t ^ γ)}, f x ^ p₁ ∂μ) ^ (q₁ / p₁)) :
    ∫⁻ y, u y ^ q ∂ν ≤
      ENNReal.ofReal (q * c ^ (q₀ * (p₀ - p) / p₀) / |q - q₀|) * A₀ *
          (∫⁻ x, f x ^ p ∂μ) ^ (q₀ / p₀) +
        ENNReal.ofReal (q * c ^ (q₁ * (p₁ - p) / p₁) / |q - q₁|) * A₁ *
          (∫⁻ x, f x ^ p ∂μ) ^ (q₁ / p₁) := by
  obtain ⟨-, hq, -, -⟩ := ne_zero_and_pos_of_div_eq hp₀ hlt₀ hlt₁ hpq₀ hpq₁ hγ₀ hγ₁
  have hp : 0 < p := hp₀.trans hlt₀
  -- The weighted truncated integrals of the two endpoints, and their bounds.
  set I₀ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (q - q₀ - 1)) *
    (∫⁻ x in {x | ENNReal.ofReal (c * t ^ γ) < f x}, f x ^ p₀ ∂μ) ^ (q₀ / p₀) with hI₀
  set I₁ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (q - q₁ - 1)) *
    (∫⁻ x in {x | f x ≤ ENNReal.ofReal (c * t ^ γ)}, f x ^ p₁ ∂μ) ^ (q₁ / p₁) with hI₁
  have hmeas₀ : Measurable I₀ := measurable_ofReal_rpow_mul_setLIntegral_rpow
    (measurableSet_ofReal_mul_rpow_lt hf c γ) hf.aemeasurable _ _ _
  have hmeas₁ : Measurable I₁ := measurable_ofReal_rpow_mul_setLIntegral_rpow
    (measurableSet_le_ofReal_mul_rpow hf c γ) hf.aemeasurable _ _ _
  have hbound₀ : ∫⁻ t in Ioi (0 : ℝ), I₀ t ≤
      ENNReal.ofReal (c ^ (q₀ * (p₀ - p) / p₀) / |q - q₀|) * (∫⁻ x, f x ^ p ∂μ) ^ (q₀ / p₀) := by
    simpa only [sub_add_cancel] using lintegral_mul_setLIntegral_ofReal_mul_rpow_lt_le (μ := μ)
      (s := q - q₀ - 1) hf hc hp₀ hpq₀ hlt₀ (by rwa [sub_add_cancel])
  have hbound₁ : ∫⁻ t in Ioi (0 : ℝ), I₁ t ≤
      ENNReal.ofReal (c ^ (q₁ * (p₁ - p) / p₁) / |q - q₁|) * (∫⁻ x, f x ^ p ∂μ) ^ (q₁ / p₁) := by
    simpa only [sub_add_cancel] using lintegral_mul_setLIntegral_le_ofReal_mul_rpow_le (μ := μ)
      (s := q - q₁ - 1) hf hc (hp.trans hlt₁) hpq₁ hlt₁ (by rwa [sub_add_cancel])
  -- Multiplying the hypothesis by `t ^ (q - 1)` turns it into a bound by the two integrands.
  have hpt : ∀ t : ℝ, 0 < t →
      ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (q - 1)) ≤ A₀ * I₀ t + A₁ * I₁ t := by
    intro t ht
    have hpow : ∀ r : ℝ, ENNReal.ofReal (t ^ (-r)) * ENNReal.ofReal (t ^ (q - 1)) =
        ENNReal.ofReal (t ^ (q - r - 1)) := fun r => by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
      congr 2
      ring
    calc _ ≤ _ * ENNReal.ofReal (t ^ (q - 1)) := mul_le_mul_left (h t ht) _
      _ = _ := by
        simp only [hI₀, hI₁, ← hpow q₀, ← hpow q₁]
        ring
  rw [lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hu hq]
  calc ENNReal.ofReal q *
        ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (q - 1))
      ≤ ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), (A₀ * I₀ t + A₁ * I₁ t) := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hpt t ht
    _ = ENNReal.ofReal q *
          (A₀ * (∫⁻ t in Ioi (0 : ℝ), I₀ t) + A₁ * ∫⁻ t in Ioi (0 : ℝ), I₁ t) := by
        rw [lintegral_add_left (hmeas₀.const_mul _), lintegral_const_mul _ hmeas₀,
          lintegral_const_mul _ hmeas₁]
    _ ≤ ENNReal.ofReal q *
          (A₀ * (ENNReal.ofReal (c ^ (q₀ * (p₀ - p) / p₀) / |q - q₀|) *
              (∫⁻ x, f x ^ p ∂μ) ^ (q₀ / p₀)) +
            A₁ * (ENNReal.ofReal (c ^ (q₁ * (p₁ - p) / p₁) / |q - q₁|) *
              (∫⁻ x, f x ^ p ∂μ) ^ (q₁ / p₁))) :=
        mul_le_mul_right (add_le_add (mul_le_mul_right hbound₀ _) (mul_le_mul_right hbound₁ _)) _
    _ = _ := by
        have hsplit : ∀ a k : ℝ, ENNReal.ofReal (q * a / k) =
            ENNReal.ofReal q * ENNReal.ofReal (a / k) := fun a k => by
          rw [mul_div_assoc, ENNReal.ofReal_mul hq.le]
        rw [hsplit, hsplit]
        ring

/-- The off-diagonal interpolation estimate for a measurable `f` and an arbitrary measure `μ`.

Only the part of `μ` carried by `{f > 0}` enters either side, and once `f` has finite `L^p` norm
that part is σ-finite by `TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top`. So the
s-finite case applies to `μ` restricted to `{f > 0}`, after the two degenerate cases (two
vanishing endpoint constants and an infinite right-hand side) are disposed of. -/
private theorem lintegral_rpow_le_of_meas_ofReal_lt_le_rpow_of_measurable
    (hf : Measurable f) (hu : AEMeasurable u ν) (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hγ₀ : (q - q₀) / γ = q₀ * (p - p₀) / p₀)
    (hγ₁ : (q - q₁) / γ = q₁ * (p - p₁) / p₁) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → ν {y | ENNReal.ofReal t < u y} ≤
      A₀ * ENNReal.ofReal (t ^ (-q₀)) *
          (∫⁻ x in {x | ENNReal.ofReal (c * t ^ γ) < f x}, f x ^ p₀ ∂μ) ^ (q₀ / p₀) +
        A₁ * ENNReal.ofReal (t ^ (-q₁)) *
          (∫⁻ x in {x | f x ≤ ENNReal.ofReal (c * t ^ γ)}, f x ^ p₁ ∂μ) ^ (q₁ / p₁)) :
    ∫⁻ y, u y ^ q ∂ν ≤
      ENNReal.ofReal (q * c ^ (q₀ * (p₀ - p) / p₀) / |q - q₀|) * A₀ *
          (∫⁻ x, f x ^ p ∂μ) ^ (q₀ / p₀) +
        ENNReal.ofReal (q * c ^ (q₁ * (p₁ - p) / p₁) / |q - q₁|) * A₁ *
          (∫⁻ x, f x ^ p ∂μ) ^ (q₁ / p₁) := by
  obtain ⟨-, hq, hq₀', hq₁'⟩ := ne_zero_and_pos_of_div_eq hp₀ hlt₀ hlt₁ hpq₀ hpq₁ hγ₀ hγ₁
  have hp : 0 < p := hp₀.trans hlt₀
  have hp₁ : 0 < p₁ := hp.trans hlt₁
  have hq₀ : 0 < q₀ := hp₀.trans_le hpq₀
  have hq₁ : 0 < q₁ := hp₁.trans_le hpq₁
  by_cases hA : A₀ = 0 ∧ A₁ = 0
  · -- Both endpoint constants vanish, and the hypothesis already forces `u` to vanish.
    have hzero := lintegral_rpow_le_of_meas_ofReal_lt_le_rpow_of_measurable_of_sFinite
      (μ := (0 : Measure α)) (A₀ := A₀) (A₁ := A₁) hf hu hp₀ hlt₀ hlt₁ hpq₀ hpq₁ hγ₀ hγ₁ hc
      fun t ht => by simpa [hA.1, hA.2] using h t ht
    simpa [hA.1, hA.2] using hzero
  rcases eq_or_ne (∫⁻ x, f x ^ p ∂μ) ∞ with htop | htop
  · -- The right-hand side is infinite.
    have hK₀ : ENNReal.ofReal (q * c ^ (q₀ * (p₀ - p) / p₀) / |q - q₀|) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (div_pos (mul_pos hq (Real.rpow_pos_of_pos hc _))
        (abs_pos.2 hq₀'))).ne'
    have hK₁ : ENNReal.ofReal (q * c ^ (q₁ * (p₁ - p) / p₁) / |q - q₁|) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (div_pos (mul_pos hq (Real.rpow_pos_of_pos hc _))
        (abs_pos.2 hq₁'))).ne'
    rw [htop, ENNReal.top_rpow_of_pos (div_pos hq₀ hp₀), ENNReal.top_rpow_of_pos (div_pos hq₁ hp₁)]
    refine le_top.trans_eq ?_
    rcases not_and_or.1 hA with hA₀ | hA₁
    · simp [ENNReal.mul_top, hK₀, hA₀]
    · simp [ENNReal.mul_top, hK₁, hA₁]
  -- `μ` restricted to `{f > 0}` is σ-finite, so in particular s-finite.
  have hσ : SigmaFinite (μ.restrict {x | 0 < f x}) :=
    sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top hf.aemeasurable hp htop
  -- A positive power of `f` vanishes off `{f > 0}`, so no truncated integral sees the complement.
  have hmain := lintegral_rpow_le_of_meas_ofReal_lt_le_rpow_of_measurable_of_sFinite
    (μ := μ.restrict {x | 0 < f x}) hf hu hp₀ hlt₀ hlt₁ hpq₀ hpq₁ hγ₀ hγ₁ hc fun t ht => by
      rw [setLIntegral_rpow_restrict_pos hf hp₀, setLIntegral_rpow_restrict_pos hf hp₁]
      exact h t ht
  rwa [lintegral_rpow_restrict_pos hf hp] at hmain

/-- **Off-diagonal Marcinkiewicz interpolation**, in distributional form.

Let `0 < p₀ < p < p₁`, `p₀ ≤ q₀` and `p₁ ≤ q₁`, and let `γ` and `q` satisfy
`(q - q₀) / γ = q₀ (p - p₀) / p₀` and `(q - q₁) / γ = q₁ (p - p₁) / p₁`. Suppose that for every
height `t > 0` the superlevel set `{u > t}` obeys the bound

`ν {u > t} ≤ A₀ t ^ (-q₀) (∫⁻ x in {f > c t ^ γ}, f ^ p₀ ∂μ) ^ (q₀ / p₀) +
  A₁ t ^ (-q₁) (∫⁻ x in {f ≤ c t ^ γ}, f ^ p₁ ∂μ) ^ (q₁ / p₁)`,

in which the part of `f` above the height `c t ^ γ` is measured in `L^{p₀}` and the part below it
in `L^{p₁}`. Then

`∫⁻ u ^ q ∂ν ≤ q c ^ (q₀ (p₀ - p) / p₀) / |q - q₀| · A₀ (∫⁻ f ^ p ∂μ) ^ (q₀ / p₀) +
  q c ^ (q₁ (p₁ - p) / p₁) / |q - q₁| · A₁ (∫⁻ f ^ p ∂μ) ^ (q₁ / p₁)`.

The two relations for `γ` say that `1 / p` and `1 / q` divide the segments from `1 / p₀` to
`1 / p₁` and from `1 / q₀` to `1 / q₁` in the same ratio; they force `γ ≠ 0` and put `q` strictly
between `q₀` and `q₁`. Applied with `u = T f` for a subadditive `T`, the hypothesis is what two
off-diagonal weak-type bounds give after splitting `f` at the height `c t ^ γ`
(`TauCeti.meas_ofReal_lt_le_add_setLIntegral_rpow`). The diagonal case `pᵢ = qᵢ`, `γ = 1` is
`TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le`. -/
theorem lintegral_rpow_le_of_meas_ofReal_lt_le_rpow
    (hf : AEMeasurable f μ) (hu : AEMeasurable u ν) (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hγ₀ : (q - q₀) / γ = q₀ * (p - p₀) / p₀)
    (hγ₁ : (q - q₁) / γ = q₁ * (p - p₁) / p₁) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → ν {y | ENNReal.ofReal t < u y} ≤
      A₀ * ENNReal.ofReal (t ^ (-q₀)) *
          (∫⁻ x in {x | ENNReal.ofReal (c * t ^ γ) < f x}, f x ^ p₀ ∂μ) ^ (q₀ / p₀) +
        A₁ * ENNReal.ofReal (t ^ (-q₁)) *
          (∫⁻ x in {x | f x ≤ ENNReal.ofReal (c * t ^ γ)}, f x ^ p₁ ∂μ) ^ (q₁ / p₁)) :
    ∫⁻ y, u y ^ q ∂ν ≤
      ENNReal.ofReal (q * c ^ (q₀ * (p₀ - p) / p₀) / |q - q₀|) * A₀ *
          (∫⁻ x, f x ^ p ∂μ) ^ (q₀ / p₀) +
        ENNReal.ofReal (q * c ^ (q₁ * (p₁ - p) / p₁) / |q - q₁|) * A₁ *
          (∫⁻ x, f x ^ p ∂μ) ^ (q₁ / p₁) := by
  have hae := hf.ae_eq_mk
  -- Replacing `f` by its measurable modification changes no truncated integral of a power of `f`.
  have hpow : ∀ r : ℝ, (fun x => f x ^ r) =ᵐ[μ] fun x => hf.mk f x ^ r := fun r =>
    hae.mono fun x hx => congrArg (· ^ r) hx
  have hset : ∀ (P : ℝ≥0∞ → Prop) (r : ℝ), ∫⁻ x in {x | P (f x)}, f x ^ r ∂μ =
      ∫⁻ x in {x | P (hf.mk f x)}, hf.mk f x ^ r ∂μ := fun P r => by
    have hsets : {x | P (f x)} =ᵐ[μ] {x | P (hf.mk f x)} :=
      hae.mono fun x hx => Iff.of_eq (congrArg P hx)
    rw [Measure.restrict_congr_set hsets]
    exact lintegral_congr_ae (ae_restrict_of_ae (hpow r))
  rw [lintegral_congr_ae (hpow p)]
  refine lintegral_rpow_le_of_meas_ofReal_lt_le_rpow_of_measurable hf.measurable_mk hu hp₀ hlt₀
    hlt₁ hpq₀ hpq₁ hγ₀ hγ₁ hc fun t ht => ?_
  rw [← hset (ENNReal.ofReal (c * t ^ γ) < ·), ← hset (· ≤ ENNReal.ofReal (c * t ^ γ))]
  exact h t ht

end TauCeti
