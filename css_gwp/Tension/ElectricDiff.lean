module

public import css_gwp.Tension.Defs
public import css_gwp.Caloric.MetricDefs
import css_gwp.Tension.ElectricDiff.Smoothing
import css_gwp.Tension.ElectricDiff.Zero
import css_gwp.Tension.Ampere
import css_gwp.Tension.Electric
import css_gwp.Tension.HighDiff
import css_gwp.Tension.LowDiff

/-!
# Section 6: difference bounds for the electric field

For two tension slices, `δF_{tx}` is bounded in `L²_{ds/s}(0, S) L²_x` with any number of
derivatives (`eq:Ftx-diff`) and at the final heat-times (`eq:Ftx-diff-low`), by
`log^{1/2}(S/s_*) (s_*^{1/2} + dist_{𝓔⁰})`.

Since `δF_{tx}` solves the linear heat equation, both follow from the bound without derivatives.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- **Electric field difference bound** (`eq:Ftx-diff`):
`‖s^{1/2}(s^{1/2}∇)^{(n)} δF_{tx}‖_{L²_{ds/s} L²} ≲ log^{1/2}(S/s₀) (s₀^{1/2} + dist_{𝓔⁰})`
for every `0 < s₀ < S/1000`. -/
theorem core_elec_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (n N M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (E E' : Fin 2 → HPlane → ℝ)
    (Ψ Ψ' : HPlane → ℂ) (s₀ : ℝ), IsTensionSlice lam S X A φ E Ψ →
    IsTensionSlice lam S X' A' φ' E' Ψ' → 0 < s₀ → s₀ < S / 1000 →
    scaleNorm (Ioo 0 S) 2
        (fun s => ∑ j, parNorm 0 (1 / 2) n 2 (fun z => ((E j z - E' j z : ℝ) : ℂ)) s) ≤
      C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  obtain ⟨C0, h0⟩ := scaleNorm_elec_diff_zero_of hlam hS N M
    (fun _ _ _ _ _ h j _ hz => IsTensionSlice.amp_eq hlam hS h j hz)
    (core_high_diff hlam hS N M) (core_low_diff hlam hS N M) (core_elec_Lp hlam 0)
  obtain ⟨Cn, hn⟩ := scaleNorm_parNorm_le_of_heat n
  refine ⟨Cn * C0, fun X X' A A' φ φ' E E' Ψ Ψ' s₀ h h' hs₀ hsS => ?_⟩
  refine (hn S (fun j z => ((E j z - E' j z : ℝ) : ℂ)) fun j => h.isBoundedHeat_sub h' j).trans ?_
  rw [ENNReal.coe_mul, mul_assoc (Cn * C0 : ℝ≥0∞), mul_assoc (Cn : ℝ≥0∞),
    ← mul_assoc (C0 : ℝ≥0∞)]
  exact mul_le_mul_right (h0 X X' A A' φ φ' E E' Ψ Ψ' s₀ h h' hs₀ hsS) _

/-- **Electric field difference bound at the final heat-time** (`eq:Ftx-diff-low`), uniformly on
`[3S/4, S)`:
`‖∇^{(n)} δF_{tx}(s)‖_{L²} ≲ log^{1/2}(S/s₀) (s₀^{1/2} + dist_{𝓔⁰})` (with the weight `s^{n/2}`). -/
theorem core_elec_diff_end {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (n N M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (E E' : Fin 2 → HPlane → ℝ)
    (Ψ Ψ' : HPlane → ℂ) (s₀ : ℝ), IsTensionSlice lam S X A φ E Ψ →
    IsTensionSlice lam S X' A' φ' E' Ψ' → 0 < s₀ → s₀ < S / 1000 →
    supNorm (Ico (3 * S / 4) S)
        (fun s => ∑ j, parNorm 0 0 n 2 (fun z => ((E j z - E' j z : ℝ) : ℂ)) s) ≤
      C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  obtain ⟨C0, h0⟩ := core_elec_diff hlam hS 0 N M
  obtain ⟨Cn, hn⟩ := supNorm_parNorm_le_of_heat n hS
  refine ⟨Cn * C0, fun X X' A A' φ φ' E E' Ψ Ψ' s₀ h h' hs₀ hsS => ?_⟩
  refine (hn (fun j z => ((E j z - E' j z : ℝ) : ℂ)) fun j => h.isBoundedHeat_sub h' j).trans ?_
  rw [ENNReal.coe_mul, mul_assoc (Cn * C0 : ℝ≥0∞), mul_assoc (Cn : ℝ≥0∞),
    ← mul_assoc (C0 : ℝ≥0∞)]
  exact mul_le_mul_right (h0 X X' A A' φ φ' E E' Ψ Ψ' s₀ h h' hs₀ hsS) _

end Magnetic
