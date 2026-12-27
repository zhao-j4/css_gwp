module

public import css_gwp.Picard.SmoothSolution.Bounds
public import css_gwp.Picard.SmoothSolution.Construction
public import css_gwp.Picard.Iterates

/-!
# Existence of smooth solutions (Appendix C)

* `exists_smooth_solution`: for smooth affine data there is a solution of (CSS-DT) on a time
  interval which depends only on the covariant energy of order `3` of the data. It is the limit of
  the Picard iterates.
* `solution_bounds` (file `css_gwp.Picard.SmoothSolution.Bounds`): persistence of regularity.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- Existence for smooth data, on a time interval which depends only on `𝓔³`. -/
theorem exists_smooth_solution (lam : ℝ) : ∃ T₀ : ℝ → ℝ, (∀ E, 0 < T₀ E) ∧
    ∀ (E T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ), 0 < E → 0 < T →
      T ≤ T₀ E → IsBackground X₀ → IsAffineDatum X₀ aI φI →
      covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E →
      ∃ (a : Pot) (φ : HPlane → ℂ), IsAffinePath T X₀ a φ ∧ (∀ z ∈ slab T, SolvesCSSDT lam a φ z) ∧
        (∀ k x, a k (0, x) = aI k x) ∧ (∀ x, φ (0, x) = φI x) ∧
        ∀ t ∈ Icc 0 T, magEnergy 3 (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E) := by
  obtain ⟨T₀, hT₀, h⟩ := picard_iterates lam
  refine ⟨T₀, hT₀, fun E T X₀ aI φI hE hT hTT hX hI hcov => ?_⟩
  obtain ⟨adf, acf, φ, -, -, hstep, hen, hbounds, hcauchy⟩ :=
    h E T X₀ aI φI hE hT hTT hX hI hcov
  exact Iterates.smooth_of_iterates hT hX hI hstep hen hbounds hcauchy

end Magnetic
