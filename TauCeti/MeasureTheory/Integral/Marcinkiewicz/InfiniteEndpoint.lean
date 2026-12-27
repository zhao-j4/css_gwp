/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.OffDiagonal
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Superlevel

/-!
Excerpt of the file `TauCeti/MeasureTheory/Integral/Marcinkiewicz/InfiniteEndpoint.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G]
  [ESeminormedAddMonoid G] {T : (α → G) → β → ℝ≥0∞} {v : α → G}
  {p p₀ p₁ q q₀ b c d e t γ : ℝ} {A₀ : ℝ≥0∞}

/-- If an `L^∞`-type bound with constant `b = 0` holds for `u`, then `u` vanishes almost
everywhere, so every positive power of it has integral `0`. -/
private theorem lintegral_rpow_eq_zero_of_ae_le_ofReal_zero_mul {u : β → ℝ≥0∞} {X : ℝ≥0∞}
    (hq : 0 < q) (h : u ≤ᵐ[ν] fun _ => ENNReal.ofReal 0 * X) : ∫⁻ y, u y ^ q ∂ν = 0 := by
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h] with y hy
  rw [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at hy
  rw [hy, ENNReal.zero_rpow_of_pos hq]

omit [OpensMeasurableSpace G] in
/-- **The truncation argument with one weak-type endpoint.** Split `v` along a null-measurable set
`S`, and suppose that `T` maps the part of `v` off `S` below the height `e t`. If `T` is
subadditive and of weak type `(p₀, q₀)` with constant `A₀`, and `d + e ≤ 1`, then `T v > t` forces
the image of the part of `v` on `S` above `d t`, so

`ν {T v > t} ≤ A₀ d ^ (-q₀) t ^ (-q₀) (∫⁻ x in S, ‖v x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀)`.

This is the form of `TauCeti.meas_ofReal_lt_le_add_setLIntegral_rpow` when the second endpoint is
an `L^∞` bound, which leaves no second term. -/
theorem meas_ofReal_lt_le_setLIntegral_rpow_of_ae_le (hv : AEMeasurable v μ) (ht : 0 < t)
    (hp₀ : 0 < p₀) (hd : 0 < d) (he : 0 ≤ e) (hde : d + e ≤ 1) {S : Set α}
    (hS : NullMeasurableSet S μ)
    (hadd : ∀ (g h : α → G), AEMeasurable g μ → AEMeasurable h μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ (g : α → G), AEMeasurable g μ → ∀ r : ℝ≥0∞,
      r ^ q₀ * ν {y | r < T g y} ≤ A₀ * (∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀))
    (hsmall : T (Sᶜ.indicator v) ≤ᵐ[ν] fun _ => ENNReal.ofReal (e * t)) :
    ν {y | ENNReal.ofReal t < T v y} ≤
      A₀ * ENNReal.ofReal (d ^ (-q₀)) * ENNReal.ofReal (t ^ (-q₀)) *
        (∫⁻ x in S, ‖v x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀) := by
  have hTv : T v ≤ᵐ[ν] T (S.indicator v) + T (Sᶜ.indicator v) := by
    simpa only [indicator_self_add_compl] using
      hadd _ _ (hv.indicator₀ hS) (hv.indicator₀ hS.compl)
  have hnull : ν {y | ENNReal.ofReal (e * t) < T (Sᶜ.indicator v) y} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hsmall] with y hy using not_lt.2 hy
  have hS₀ : ∫⁻ x, ‖S.indicator v x‖ₑ ^ p₀ ∂μ = ∫⁻ x in S, ‖v x‖ₑ ^ p₀ ∂μ := by
    simp_rw [eNorm_indicator_rpow S v hp₀]
    exact lintegral_indicator₀ hS _
  calc ν {y | ENNReal.ofReal t < T v y}
      ≤ ν ({y | ENNReal.ofReal (d * t) < T (S.indicator v) y} ∪
          {y | ENNReal.ofReal (e * t) < T (Sᶜ.indicator v) y}) :=
        measure_mono_ae (setOf_ofReal_lt_ae_le_union ht.le hd.le he hde hTv)
    _ ≤ ν {y | ENNReal.ofReal (d * t) < T (S.indicator v) y} + 0 :=
        (measure_union_le _ _).trans_eq (by rw [hnull])
    _ ≤ ENNReal.ofReal ((d * t) ^ (-q₀)) *
          (A₀ * (∫⁻ x, ‖S.indicator v x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀)) := by
        rw [add_zero]
        exact meas_ofReal_lt_le_of_weak (mul_pos hd ht) (hweak₀ _ (hv.indicator₀ hS) _)
    _ = _ := by
        rw [hS₀, Real.mul_rpow hd.le ht.le, ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
        ring

/-- The auxiliary exponents `(2 γ p / (2 γ - 1), 2 q)` satisfy the relation of a second endpoint
in the distributional estimate `TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le_rpow` at the height
exponent `γ`. For `γ ≥ 1` the first one exceeds `p`, and for `γ < 0` it lies in `(0, p)`. -/
private theorem auxiliary_exponents (hp : 0 < p) (hpq : p ≤ q) (hγ : 1 ≤ γ ∨ γ < 0) :
    (q - 2 * q) / γ = 2 * q * (p - 2 * γ * p / (2 * γ - 1)) / (2 * γ * p / (2 * γ - 1)) ∧
      2 * γ * p / (2 * γ - 1) ≤ 2 * q ∧
      (1 ≤ γ → p < 2 * γ * p / (2 * γ - 1)) ∧
      (γ < 0 → 0 < 2 * γ * p / (2 * γ - 1) ∧ 2 * γ * p / (2 * γ - 1) < p) := by
  have hγ0 : γ ≠ 0 := by rcases hγ with h | h <;> [linarith; exact h.ne]
  have hγ1 : 2 * γ - 1 ≠ 0 := by rcases hγ with h | h <;> linarith
  refine ⟨by field_simp; ring, ?_, fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · rcases hγ with h | h
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff_of_neg (by linarith)]; nlinarith
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · exact div_pos_of_neg_of_neg (by nlinarith) (by linarith)
  · rw [div_lt_iff_of_neg (by linarith)]; nlinarith

/-- Interpolation from a weak-type bound on the part of `v` above the height `c t ^ γ` alone, when
`T` maps the part below it under `e t`; this needs `p₀ < p` and `1 ≤ γ`. -/
private theorem lintegral_rpow_le_of_ae_le_lower (hv : AEMeasurable v μ)
    (hTv : AEMeasurable (T v) ν) (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hpq₀ : p₀ ≤ q₀) (hpq : p ≤ q)
    (hγ : 1 ≤ γ) (hγ₀ : (q - q₀) / γ = q₀ * (p - p₀) / p₀) (hc : 0 < c) (hd : 0 < d)
    (he : 0 ≤ e) (hde : d + e ≤ 1)
    (hadd : ∀ (g h : α → G), AEMeasurable g μ → AEMeasurable h μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ (g : α → G), AEMeasurable g μ → ∀ r : ℝ≥0∞,
      r ^ q₀ * ν {y | r < T g y} ≤ A₀ * (∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀))
    (hsmall : ∀ t : ℝ, 0 < t →
      T ({x | ‖v x‖ₑ ≤ ENNReal.ofReal (c * t ^ γ)}.indicator v) ≤ᵐ[ν]
        fun _ => ENNReal.ofReal (e * t)) :
    ∫⁻ y, T v y ^ q ∂ν ≤
      ENNReal.ofReal (q * c ^ (q₀ * (p₀ - p) / p₀) / |q - q₀|) *
        (A₀ * ENNReal.ofReal (d ^ (-q₀))) * (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (q₀ / p₀) := by
  have hp : 0 < p := hp₀.trans hlt₀
  obtain ⟨hγ₁, hpq₁, hlt₁, -⟩ := auxiliary_exponents hp hpq (Or.inl hγ)
  have h := lintegral_rpow_le_of_meas_ofReal_lt_le_rpow
    (A₀ := A₀ * ENNReal.ofReal (d ^ (-q₀))) (A₁ := 0) hv.eNorm hTv hp₀ hlt₀
    (hlt₁ hγ) hpq₀ hpq₁ hγ₀ hγ₁ hc fun t ht => by
      have hS : NullMeasurableSet {x | ENNReal.ofReal (c * t ^ γ) < ‖v x‖ₑ} μ :=
        nullMeasurableSet_lt aemeasurable_const hv.eNorm
      have hSc : {x | ENNReal.ofReal (c * t ^ γ) < ‖v x‖ₑ}ᶜ =
          {x | ‖v x‖ₑ ≤ ENNReal.ofReal (c * t ^ γ)} := by
        ext x
        simp
      rw [zero_mul, zero_mul, add_zero]
      exact meas_ofReal_lt_le_setLIntegral_rpow_of_ae_le hv ht hp₀ hd he hde hS hadd hweak₀
        (hSc ▸ hsmall t ht)
  simpa only [mul_zero, zero_mul, add_zero] using h

/-! ### An `L^∞` bound at the second endpoint -/

/-- The exponents of interpolation between weak type `(p₀, q₀)` and an `L^∞` bound: `p₀ < p`,
`q₀ < q`, `p ≤ q`, and the relations of the height exponent `γ = 1`. -/
private theorem exponents_top (hp₀ : 0 < p₀) (hpq₀ : p₀ ≤ q₀) {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (hp : p⁻¹ = (1 - θ) / p₀) (hq : q⁻¹ = (1 - θ) / q₀) :
    p₀ < p ∧ q₀ < q ∧ p ≤ q ∧ (q - q₀) / 1 = q₀ * (p - p₀) / p₀ ∧
      q₀ * (p₀ - p) / p₀ = q₀ - q ∧ q₀ / p₀ = q / p := by
  have hθ : 0 < 1 - θ := by linarith
  have hq₀ : 0 < q₀ := hp₀.trans_le hpq₀
  have hp' : p = p₀ / (1 - θ) := by rw [← inv_inv p, hp, inv_div]
  have hq' : q = q₀ / (1 - θ) := by rw [← inv_inv q, hq, inv_div]
  subst hp' hq'
  refine ⟨(lt_div_iff₀ hθ).2 (by nlinarith), (lt_div_iff₀ hθ).2 (by nlinarith),
    div_le_div_of_nonneg_right hpq₀ hθ.le, ?_, ?_, ?_⟩ <;> field_simp

/-- **Off-diagonal Marcinkiewicz interpolation with an `L^∞` endpoint.** Let `T` be a subadditive
operator of weak type `(p₀, q₀)` with constant `A₀`,

`r ^ q₀ * ν {T g > r} ≤ A₀ * (∫⁻ ‖g‖ ^ p₀ ∂μ) ^ (q₀ / p₀)` for every `g` and every `r`,

with `0 < p₀ ≤ q₀`, and bounded on `L^∞`, `T g ≤ b ‖g‖_∞`. For `0 < θ < 1` let
`1 / p = (1 - θ) / p₀` and `1 / q = (1 - θ) / q₀`. Then `T` is of strong type `(p, q)`:

`∫⁻ (T v) ^ q ∂ν ≤ q / (q - q₀) · A₀ d ^ (-q₀) · (b / e) ^ (q - q₀) · (∫⁻ ‖v‖ ^ p ∂μ) ^ (q / p)`,

for any splitting parameters `d, e > 0` with `d + e ≤ 1`. For `p₀ = q₀ = 1` this is the diagonal
theorem `TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup` at its height parameter
`c = e / b`, with the same constant. -/
theorem lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup (hv : AEMeasurable v μ)
    (hTv : AEMeasurable (T v) ν) (hp₀ : 0 < p₀) (hpq₀ : p₀ ≤ q₀) {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (hp : p⁻¹ = (1 - θ) / p₀) (hq : q⁻¹ = (1 - θ) / q₀) (hb : 0 ≤ b)
    (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1)
    (hadd : ∀ (g h : α → G), AEMeasurable g μ → AEMeasurable h μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ (g : α → G), AEMeasurable g μ → ∀ r : ℝ≥0∞,
      r ^ q₀ * ν {y | r < T g y} ≤ A₀ * (∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ) ^ (q₀ / p₀))
    (hinfty : ∀ (g : α → G), AEMeasurable g μ →
      T g ≤ᵐ[ν] fun _ => ENNReal.ofReal b * eLpNormEssSup g μ) :
    ∫⁻ y, T v y ^ q ∂ν ≤
      ENNReal.ofReal (q / (q - q₀)) * (A₀ * ENNReal.ofReal (d ^ (-q₀))) *
        ENNReal.ofReal ((b / e) ^ (q - q₀)) * (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (q / p) := by
  obtain ⟨hlt₀, hqq, hpq, hγ₀, hE, hratio⟩ := exponents_top hp₀ hpq₀ hθ₀ hθ₁ hp hq
  have hq : 0 < q := (hp₀.trans hlt₀).trans_le hpq
  rcases hb.eq_or_lt with rfl | hb
  · -- With `b = 0` the operator vanishes almost everywhere.
    rw [lintegral_rpow_eq_zero_of_ae_le_ofReal_zero_mul hq (hinfty v hv)]
    exact zero_le
  -- Below the height `(e / b) t` the part of `v` is mapped under `e t`.
  refine (lintegral_rpow_le_of_ae_le_lower hv hTv hp₀ hlt₀ hpq₀ hpq le_rfl hγ₀ (div_pos he hb) hd
    he.le hde hadd hweak₀ fun t ht => ?_).trans_eq ?_
  · have hR : NullMeasurableSet {x | ‖v x‖ₑ ≤ ENNReal.ofReal (e / b * t ^ (1 : ℝ))} μ :=
      nullMeasurableSet_le hv.eNorm aemeasurable_const
    filter_upwards [hinfty _ (hv.indicator₀ hR)] with y hy
    refine hy.trans ?_
    have hsup : eLpNormEssSup ({x | ‖v x‖ₑ ≤ ENNReal.ofReal (e / b * t ^ (1 : ℝ))}.indicator v) μ ≤
        ENNReal.ofReal (e / b * t ^ (1 : ℝ)) :=
      eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x => by
        by_cases hx : x ∈ {x | ‖v x‖ₑ ≤ ENNReal.ofReal (e / b * t ^ (1 : ℝ))}
        · rwa [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, eNorm_zero]
          exact zero_le)
    calc _ ≤ ENNReal.ofReal b * ENNReal.ofReal (e / b * t ^ (1 : ℝ)) := by gcongr
      _ = ENNReal.ofReal (e * t) := by
          rw [← ENNReal.ofReal_mul hb.le, Real.rpow_one]
          congr 1
          field_simp
  · rw [hE, hratio, ← neg_sub q q₀, Real.rpow_neg_eq_inv_rpow, inv_div, abs_of_pos (sub_pos.2 hqq),
      mul_div_right_comm, ENNReal.ofReal_mul (div_pos hq (sub_pos.2 hqq)).le]
    ring

/-! ### The diagonal case `p₀ = q₀ = 1` -/

/-- **Marcinkiewicz interpolation between weak type `(1, 1)` and `L^∞`.** Let `T` be a subadditive
operator of weak type `(1, 1)` with constant `A`, `s * ν {T g > s} ≤ A * ∫⁻ ‖g‖ ∂μ`, and bounded on
`L^∞`, `T g ≤ b ‖g‖_∞`. Then `T` is of strong type `(p, p)` for every `1 < p < ∞`:

`∫⁻ (T v) ^ p ∂ν ≤ p c ^ (1 - p) / (p - 1) · d⁻¹ A · ∫⁻ ‖v‖ ^ p ∂μ`,

for any splitting parameters `c, d > 0` with `b c + d ≤ 1`. This is the case `p₀ = q₀ = 1` of
`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup` with `e = b c`; its
distributional form is `TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le`. -/
theorem lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup {A : ℝ≥0∞}
    (hv : AEMeasurable v μ) (hTv : AEMeasurable (T v) ν) (hp : 1 < p)
    (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) (hbcd : b * c + d ≤ 1)
    (hadd : ∀ (g h : α → G), AEMeasurable g μ → AEMeasurable h μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak : ∀ (g : α → G), AEMeasurable g μ → ∀ s : ℝ≥0∞,
      s * ν {y | s < T g y} ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (hinfty : ∀ (g : α → G), AEMeasurable g μ → T g ≤ᵐ[ν]
      fun _ => ENNReal.ofReal b * eLpNormEssSup g μ) :
    ∫⁻ y, T v y ^ p ∂ν ≤
      ENNReal.ofReal (p * c ^ (1 - p) / (p - 1)) * (ENNReal.ofReal d⁻¹ * A) *
        ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := one_pos.trans hp
  rcases hb.eq_or_lt with rfl | hb
  · -- With `b = 0` the operator vanishes almost everywhere.
    rw [lintegral_rpow_eq_zero_of_ae_le_ofReal_zero_mul hp0 (hinfty v hv)]
    exact zero_le
  -- Interpolate at `θ = 1 - 1 / p` with the splitting parameter `e = b c`.
  have h := lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow_of_le_eLpNormEssSup (p := p) (q := p)
    (θ := 1 - p⁻¹) (e := b * c) hv hTv one_pos le_rfl (sub_pos.2 (inv_lt_one_of_one_lt₀ hp))
    (sub_lt_self _ (inv_pos.2 hp0)) (by ring) (by ring) hb.le hd (mul_pos hb hc)
    (by linarith) hadd (fun g hg r => by simpa only [ENNReal.rpow_one, div_one] using hweak g hg r)
    hinfty
  have hbc : (b / (b * c)) ^ (p - 1) = c ^ (1 - p) := by
    rw [div_mul_cancel_left₀ hb.ne', Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, neg_sub]
  refine h.trans_eq ?_
  rw [hbc, Real.rpow_neg_one, div_self hp0.ne', ENNReal.rpow_one, mul_div_right_comm,
    ENNReal.ofReal_mul (div_pos hp0 (sub_pos.2 hp)).le]
  ring

end TauCeti
