module

public import css_gwp.Difference.Defs
public import css_gwp.Picard.Defs

/-!
# Definitions for Section 11

* `IsSmoothCT`: smooth solutions of (dP-CSS) in caloric-temporal gauge with data in Coulomb gauge.
* `IsSmoothCTSeq`: a sequence of such solutions whose data converge in `𝔈`.
* `IsLimitCT`: uniform limits of smooth solutions in caloric-temporal gauge. Finite-energy solutions
  are defined in `css_gwp.Conclusion.Distributional.Defs`, in the sense of distributions.
* `IsGaugeToDT`, `gaugePot`: the gauge transformation from caloric-temporal to DeTurck gauge.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

/-- `(A, φ)` is a smooth solution of (dP-CSS) on `[0, T] × ℝ² × [0, S]` in caloric-temporal gauge,
with data in Coulomb gauge. The divergence `∂^jA_j(0, s)` does not depend on `s`, so that the
condition at `s = S` says that the data at `s = 0` are in Coulomb gauge. -/
structure IsSmoothCT (lam T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) : Prop where
  dp : IsSmoothDP lam T S A φ X
  gauge : IsCaloricTemporal T S A
  coulomb : ∀ x, A.divX 0 S x = 0

/-- A sequence of smooth solutions in caloric-temporal gauge whose data converge to `X₀` in the
metric `dist_𝔈`, and whose Gauss tension fields are bounded by `Γ`. -/
structure IsSmoothCTSeq (lam T S Γ : ℝ) (A : ℕ → DConn) (φ : ℕ → DSpace → ℂ)
    (X : ℕ → ℝ → ℝ → FEConfig) (X₀ : FEConfig) : Prop where
  sol : ∀ n, IsSmoothCT lam T S (A n) (φ n) (X n)
  gauss : ∀ n, eLpNorm (X n 0 0).G ⊤ volume ≤ ENNReal.ofReal Γ
  conv : Tendsto (fun n => distE (X n 0 0) X₀) atTop (𝓝 0)

/-- The path `X` on `[0, T]` is a limit of smooth solutions of (CSS) in caloric-temporal gauge: the
limit, uniformly in the metric `dist_𝔈`, of smooth solutions with data in Coulomb gauge and with
uniformly bounded Gauss tension fields. -/
def IsLimitCT (lam T S : ℝ) (X : ℝ → FEConfig) : Prop :=
  ∃ (Γ : ℝ) (A : ℕ → DConn) (φ : ℕ → DSpace → ℂ) (Y : ℕ → ℝ → ℝ → FEConfig),
    (∀ n, IsSmoothCT lam T S (A n) (φ n) (Y n)) ∧
    (∀ n, eLpNorm (Y n 0 0).G ⊤ volume ≤ ENNReal.ofReal Γ) ∧
    Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (Y n t 0) (X t)) atTop (𝓝 0)

/-- `χ = -(∂_t - Δ)⁻¹(Ā_t - ∂^jĀ_j)`, the gauge transformation from caloric-temporal gauge to
DeTurck gauge: `χ ∈ C^∞([0, T]; H^∞)` solves `∂_tχ - Δχ = ∂^jĀ_j - Ā_t` with `χ(0) = 0`. -/
structure IsGaugeToDT (T : ℝ) (A : DConn) (χ : HPlane → ℝ) : Prop where
  path : HinfPath T χ
  heat : ∀ z ∈ slab T, fderiv ℝ χ z es - lap ex χ z = A.divX z.1 0 z.2 - A (0, z) dt
  init : ∀ x : Plane, χ (0, x) = 0

/-- The magnetic potential `Ā_k + ∂_kχ`. -/
def gaugePot (A : DConn) (χ : HPlane → ℝ) : Pot := fun k z =>
  A (0, z) (dx k) + fderiv ℝ (fun y : Plane => χ (z.1, y)) z.2 (e k)

end Magnetic
