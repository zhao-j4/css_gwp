module

public import css_gwp.Tension.SchrodingerDiff.Main
import css_gwp.Tension.Electric
import css_gwp.Tension.ElectricDiff
import css_gwp.Tension.Schrodinger

/-!
# Section 6: the difference estimate for the Schrödinger tension field

The estimate `δ CSS`, obtained from `lem:diff-smooth` (`parabolic_difference`) applied to the
equation (5.4) for the Schrödinger tension field. The helper modules are:

* `css_gwp.Tension.SchrodingerDiff.Terms`: differences of products of two and three factors;
* `css_gwp.Tension.SchrodingerDiff.Pointwise`, `Words`: the difference of the sources at one
  heat-time;
* `css_gwp.Tension.SchrodingerDiff.Fields`: bounds for one caloric extension;
* `css_gwp.Tension.SchrodingerDiff.High`: the heat-times above `s₀`;
* `css_gwp.Tension.SchrodingerDiff.Main`: the heat-times below `s₀` and the difference estimate.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

/-- **The difference estimate for the Schrödinger tension field** (Section 6, the bound for
`δ CSS`): for `n ≤ N + 1` and `0 < s₀ < S / 1000`,
`‖δ(s^{1/2}𝐃)^{(n)}Ψ‖_{L^∞_s L²} + ‖δ(s^{1/2}𝐃)^{(n+1)}Ψ‖_{L²_{ds/s} L²}` is at most
`C (1 + ‖Ā‖₄ + ‖Ā'‖₄) log^{1/2}(S/s₀) (s₀^{1/2} + dist_{𝓔⁰})`. -/
theorem core_schr_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (E E' : Fin 2 → HPlane → ℝ)
    (Ψ Ψ' : HPlane → ℂ) (s₀ : ℝ) (n : ℕ), IsTensionSlice lam S X A φ E Ψ →
    IsTensionSlice lam S X' A' φ' E' Ψ' → 0 < s₀ → s₀ < S / 1000 → n ≤ N + 1 →
    supNorm (Ioo 0 S) (parNormDiff A A' 0 n 2 Ψ Ψ') +
        scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (n + 1) 2 Ψ Ψ') ≤
      C * (1 + ∑ k, (eLpNorm (X.a k) 4 volume + eLpNorm (X'.a k) 4 volume)) *
        ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') :=
  schr_diff_of_bounds hlam hS N M (core_elec_Lp hlam 0) (fun n => core_elec_diff hlam hS n N M)
    (fun K n => core_schrSource_envelope hlam K n) (fun K n => core_schr_envelope hlam K n)

end Magnetic
