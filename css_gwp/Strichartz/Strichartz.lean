module

public import css_gwp.Strichartz.ShortTime
public import css_gwp.Strichartz.Strichartz.Glue
public import css_gwp.Strichartz.Gronwall

/-!
# Section 8: the Strichartz estimate for the linear paradifferential equation

The second part (`eq:paralinear-str`) of Proposition 8.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- **Proposition 8.1, (8.2)** (`eq:paralinear-str`), the Strichartz estimate for (Paralin) in
caloric-temporal gauge with initial data in Coulomb gauge. The constant `C` in the exponential only
depends on `lam`. -/
theorem para_strichartz {lam : ℝ} (hlam : 0 < lam) : ∃ C : ℝ≥0, ∀ (S T₀ : ℝ) (p q : ℝ≥0∞), 0 < S →
    IsAdmissible p q → ∃ K : ℝ≥0, ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ)
    (X : ℝ → ℝ → FEConfig) (u : HPlane → ℂ) (s : ℝ), 0 < T → T ≤ T₀ →
    IsSmoothDP lam T S A φ X → IsCaloricTemporal T S A → (∀ x, A.divX 0 S x = 0) →
    HinfPath T u → s ∈ Ioc 0 S →
    ENNReal.ofReal (s ^ ((p⁻¹).toReal / 2)) * mixedNorm (Ioo 0 T) p q u ≤
      K * (scaledNormLe (A.slice 0 s) s 1 (sl u 0) +
          ∫⁻ t in Ioo 0 T, scaledNormLe (A.slice t s) s 1 (sl (paraOp (A.atS s) u) t)) *
        ENNReal.ofReal (Real.exp (C * (∫⁻ t in Ioo 0 T, cSharp S X φ t s).toReal)) := by
  obtain ⟨Cg, hg⟩ := para_gronwall hlam 1
  refine ⟨Cg, fun S T₀ p q hS hpq => ?_⟩
  obtain ⟨K₁, h₁⟩ := short_time_strichartz hlam hS T₀ hpq
  exact paralin_strichartz_of Cg hg
    (fun T S A φ X s hT hS hsol hs => hsol.lintegral_cSharp_ne_top hS (Ioc_subset_Icc_self hs))
    hS hpq K₁ h₁

end Magnetic
