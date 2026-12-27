/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Basic
import TauCeti.Analysis.PDE.Schrodinger.Dispersive
import TauCeti.Analysis.PDE.Strichartz.TTStar
import TauCeti.Data.ENNReal.Inv

/-!
Excerpt of the file `TauCeti/Analysis/PDE/Schrodinger/Strichartz.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace InnerProduct

namespace TauCeti

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-! ### Every dimension, at the non-endpoint admissible pairs -/

section Admissible

variable {p q : ℝ≥0} {r r' : ℝ≥0∞} [r'.HolderConjugate r]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In dimension `n ≥ 1`, the spatial exponent `r ≠ 0` of an admissible pair
`2 / q + n / r = n / 2`, with any time exponent `q`, including `q = ∞`, satisfies `2 ≤ r`. -/
theorem two_le_of_admissible_of_finrank_pos {q : ℝ≥0∞} (hE : 0 < Module.finrank ℝ E)
    (hr0 : r ≠ 0)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    2 ≤ r := by
  have hn0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hE
  exact ENNReal.two_le_of_toReal_inv_le hr0 (by nlinarith [ENNReal.toReal_nonneg (a := q⁻¹)])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Admissibility `2 / q + n / r = n / 2` with `0 < q` forces `n > 0`. -/
theorem finrank_pos_of_admissible (hq : 0 < q)
    (hqr : 2 / (q : ℝ) + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    0 < Module.finrank ℝ E := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  have hq0 : (0 : ℝ) < 2 / q := div_pos two_pos (by exact_mod_cast hq)
  simp only [h, Nat.cast_zero, zero_mul, add_zero, zero_div] at hqr
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Admissibility `2 / q + n / r = n / 2` with `0 < q` forces `n > 0`, hence `1 / r < 1 / 2`, so
`2 ≤ r`. -/
theorem two_le_of_admissible (hq : 0 < q) (hr0 : r ≠ 0)
    (hqr : 2 / (q : ℝ) + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    2 ≤ r :=
  two_le_of_admissible_of_finrank_pos (q := q) (finrank_pos_of_admissible hq hqr) hr0
    (by simpa [div_eq_mul_inv] using hqr)

/-- In every dimension `n`, the time pairings `S(s) S(t)* = S(s - t)` of the Schrödinger
propagator decay from `L^{r'}` to `L^r` like `|s - t| ^ (-2 / q)` along an admissible pair
`2 / q + n / r = n / 2` with `2 < q`. -/
private theorem eLpNorm_schrodingerPropagator_adjoint_le (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    {s t : ℝ} (hst : s ≠ t) (g : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (schrodingerPropagator ℂ s (((schrodingerPropagator ℂ t)†) g)) r volume ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(2 / q : ℝ))) * ‖s - t‖ₑ ^ (-(2 / q : ℝ)) *
        eLpNorm g r' volume := by
  have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
  have hr := two_le_of_admissible (zero_lt_two.trans hq) (ENNReal.HolderConjugate.ne_zero r r')
    hqr
  have hk : ENNReal.ofReal ((4 * Real.pi) ^ (-(2 / q : ℝ))) * ‖s - t‖ₑ ^ (-(2 / q : ℝ)) =
      ENNReal.ofReal ((4 * Real.pi * |s - t|) ^
        (-(Module.finrank ℝ E : ℝ) * (1 / 2 - (r⁻¹).toReal))) := by
    have hexp : -(Module.finrank ℝ E : ℝ) * (1 / 2 - (r⁻¹).toReal) = -(2 / q : ℝ) := by
      linarith
    rw [hexp, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos (abs_pos.2 hst'),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (abs_nonneg _)]
  rw [schrodingerPropagator_def, schrodingerPropagator_def, adjoint_phasePropagator,
    ← phasePropagator_add_apply, ← sub_eq_add_neg, ← schrodingerPropagator_def, hk]
  exact eLpNorm_schrodingerPropagator_le_of_two_le hst' hr g

/-- **The Strichartz estimate for the Schrödinger equation** in every dimension `n`, in weak
form, at a non-endpoint admissible pair: `2 < q < ∞` and `2 / q + n / r = n / 2`, with `p` and
`r'` the Hölder conjugates of `q` and `r`. There is `C` such that for every `f ∈ L²(E)` and every
almost everywhere strongly measurable `G : ℝ → L²(E)` for which `t ↦ S(-t) G(t)` is integrable,

`|∫ ⟪S(t) f, G(t)⟫ dt| ≤ C ‖f‖₂ ‖G‖_{L^p_t L^{r'}_x}`.

This is `‖S(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖₂` tested against `G`. -/
theorem exists_enorm_integral_inner_schrodingerPropagator_le (hq : 2 < q)
    (hpq : p.HolderConjugate q)
    (hqr : 2 / (q : ℝ) + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)),
      AEStronglyMeasurable G → Integrable (fun t ↦ schrodingerPropagator ℂ (-t) (G t)) →
      ‖∫ t, ⟪schrodingerPropagator ℂ t f, G t⟫_ℂ‖ₑ ≤
        C * ‖f‖ₑ * eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume := by
  obtain ⟨C, hC⟩ := exists_enorm_integral_inner_apply_le (𝕜 := ℂ)
    (H := Lp ℂ 2 (volume : Measure E)) (E := ℂ) (X := E) (μ := volume) (r := r) (r' := r') hq hpq
  refine ⟨C * (ENNReal.ofReal ((4 * Real.pi) ^ (-(2 / q : ℝ))) ^ (2⁻¹ : ℝ)).toNNReal,
    fun f G hG hSG => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (by finiteness)]
  exact hC (schrodingerPropagator ℂ) _
    (fun s t hst g ↦ eLpNorm_schrodingerPropagator_adjoint_le hq hqr hst g) f G hG
    (by simpa only [adjoint_phasePropagator] using hSG)

end Admissible

end TauCeti
