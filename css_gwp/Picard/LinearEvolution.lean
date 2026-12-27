module

public import css_gwp.Picard.LinearEvolution.Smooth

/-!
# Linear evolution equations in `C^∞([0, T]; H^∞)`

Existence for `∂_t u = κ Δ u + 2 b · ∇ u + c u + f`, `Re κ ≥ 0`, with `b, c ∈ C_b^∞`,
`f ∈ C^∞([0, T]; H^∞)` and `u(0) = u₀ ∈ H^∞`: the heat equation (`κ = 1`) and the magnetic
Schrödinger equation (`κ = i`), used in Appendix C of the paper.

The regularised solutions of `css_gwp.Picard.LinearEvolution.Approx` are bounded in every `H^N`
and converge in `L²`, hence, by interpolation and the Agmon inequality, uniformly with all spatial
derivatives. The limit satisfies the equation, and `hinfPath_of_family` gives the smoothness in
`(t, x)`.

* `css_gwp.Picard.LinearEvolution.Words`: Leibniz and commutator bounds in `H^∞(ℝ²)`.
* `css_gwp.Picard.LinearEvolution.Energy`: the energy estimate, interpolation, Agmon.
* `css_gwp.Picard.LinearEvolution.Mollify`: convolution operators on `L²`.
* `css_gwp.Picard.LinearEvolution.Data`: coefficients, source and time slices.
* `css_gwp.Picard.LinearEvolution.ODE`: linear equations in Banach spaces.
* `css_gwp.Picard.LinearEvolution.Approx`: the regularised equation.
* `css_gwp.Picard.LinearEvolution.Bounds`: uniform bounds and Cauchy property.
* `css_gwp.Picard.LinearEvolution.Limit`: the limit and its time slices.
* `css_gwp.Picard.LinearEvolution.Smooth`: the equation and the smoothness in `(t, x)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section
namespace Magnetic

/-- **Linear evolution equations** (Appendix C): existence in `C^∞([0, T]; H^∞)` for
`∂_t u = κ Δu + 2 b · ∇u + c u + f`, `u(0) = u₀`, with `Re κ ≥ 0`: the heat equation (`κ = 1`) and
the magnetic Schrödinger equation (`κ = i`). -/
theorem exists_linear_evolution {T : ℝ} (hT : 0 < T) {κ : ℂ} (hκ : 0 ≤ κ.re) {b : Pot}
    (hb : ∀ k, CbPath T (b k)) {c f : HPlane → ℂ} (hc : CbPath T c) (hf : HinfPath T f)
    {u₀ : Plane → ℂ} (hu₀ : Hinf u₀) : ∃ u : HPlane → ℂ, HinfPath T u ∧ (∀ x, u (0, x) = u₀ x) ∧
      ∀ z ∈ slab T, fderiv ℝ u z es = κ * lap ex u z +
        ∑ k, 2 * (b k z : ℂ) * fderiv ℝ u z (ex k) + c z * u z + f z := by
  let d : LinEvo.Data := ⟨T, κ, b, c, f, u₀, hT, hκ, hb, hc, hf, hu₀⟩
  exact ⟨d.V [], d.hinfPath_V, d.V_zero, fun z hz => d.V_eq hz⟩

end Magnetic
