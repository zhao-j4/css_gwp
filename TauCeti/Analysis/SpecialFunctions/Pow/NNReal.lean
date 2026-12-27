/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
Excerpt of the file `TauCeti/Analysis/SpecialFunctions/Pow/NNReal.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open scoped ENNReal NNReal Topology

namespace ENNReal

/-- Raising `x ^ y` to the power `z / y` gives `x ^ z` in `ℝ≥0∞`, for `y ≠ 0`. -/
theorem rpow_rpow_div_cancel (x : ℝ≥0∞) {y : ℝ} (z : ℝ) (hy : y ≠ 0) :
    (x ^ y) ^ (z / y) = x ^ z := by
  rw [← rpow_mul, mul_div_cancel₀ z hy]

/-- If `X ^ r ≤ C * X ^ (r - 1)` for a finite `X`, then `X ≤ C`. -/
theorem le_of_rpow_le_mul_rpow_sub_one {X C : ℝ≥0∞} {r : ℝ} (hX : X ≠ ∞)
    (h : X ^ r ≤ C * X ^ (r - 1)) : X ≤ C := by
  rcases eq_or_ne X 0 with hX0 | hX0
  · simp [hX0]
  have hXr : X ^ r = X ^ (r - 1) * X := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring]
    rw [rpow_add _ _ hX0 hX, rpow_one]
  have hpow0 : X ^ (r - 1) ≠ 0 := by simp [rpow_eq_zero_iff, hX0, hX]
  rw [hXr, mul_comm C] at h
  exact (ENNReal.mul_le_mul_iff_right hpow0 (rpow_ne_top_of_ne_zero hX0 hX)).1 h

/-- For `p ∈ [0, 1]`, the powers `x ^ p` and `x ^ (1 - p)` multiply back to `x`. -/
theorem rpow_mul_rpow_one_sub (x : ℝ≥0∞) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    x ^ p * x ^ (1 - p) = x := by
  rw [← rpow_add_of_nonneg _ _ hp₀ (sub_nonneg.2 hp₁), add_sub_cancel, rpow_one]

/-- The product `x ^ y * x ^ z` is at most `x ^ (y + z)`, for every `x` and all real `y` and `z`;
this is the `ℝ≥0∞` form of `Real.le_rpow_add`. Away from `0` and `∞` it is an equality. At `0` and
at `∞` either the right side is `∞`, or one of the two factors on the left vanishes, or both
exponents vanish. -/
theorem le_rpow_add (x : ℝ≥0∞) (y z : ℝ) : x ^ y * x ^ z ≤ x ^ (y + z) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases lt_or_ge (y + z) 0 with hyz | hyz
    · simp [zero_rpow_of_neg hyz]
    rcases lt_or_ge 0 y with hy | hy
    · simp [zero_rpow_of_pos hy]
    rcases lt_or_ge 0 z with hz | hz
    · simp [zero_rpow_of_pos hz]
    obtain rfl : y = 0 := by linarith
    obtain rfl : z = 0 := by linarith
    simp
  rcases eq_or_ne x ∞ with rfl | hxtop
  · rcases lt_or_ge 0 (y + z) with hyz | hyz
    · simp [top_rpow_of_pos hyz]
    rcases lt_or_ge y 0 with hy | hy
    · simp [top_rpow_of_neg hy]
    rcases lt_or_ge z 0 with hz | hz
    · simp [top_rpow_of_neg hz]
    obtain rfl : y = 0 := by linarith
    obtain rfl : z = 0 := by linarith
    simp
  exact (rpow_add _ _ hx0 hxtop).ge

/-- The constant that Marcinkiewicz interpolation at the height `2⁻¹ * t` produces from a weak-type
`(1, 1)` constant `A` and the `L^∞` constant `1`: the factor `2` of `2 * A` and the power
`2⁻¹ ^ (1 - p) = 2 ^ (p - 1)` combine into `2 * p * 2 ^ (p - 1) / (p - 1)`. -/
theorem ofReal_mul_inv_two_rpow_div_mul_two_mul (p : ℝ) (A : ℝ≥0∞) :
    ENNReal.ofReal (p * (2 : ℝ)⁻¹ ^ (1 - p) / (p - 1)) * (2 * A) =
      ENNReal.ofReal (2 * p * 2 ^ (p - 1) / (p - 1)) * A := by
  have hinv : ((2 : ℝ))⁻¹ ^ (1 - p) = 2 ^ (p - 1) := by
    rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
  have hsplit : 2 * p * 2 ^ (p - 1) / (p - 1) = 2 * (p * 2 ^ (p - 1) / (p - 1)) := by ring
  rw [hinv, hsplit, ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ofReal_ofNat]
  ring

end ENNReal

namespace NNReal

end NNReal

namespace Real

end Real

namespace TauCeti

end TauCeti
