module

public import css_gwp.Strichartz.ShortTime.Core
public import css_gwp.Strichartz.Classical

/-!
# Section 8: the Strichartz estimate on short time intervals

Lemma 8.4 of the paper (`eq:semi-classical-strichartz`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- **Lemma 8.4, (8.5)** (`eq:semi-classical-strichartz`), the Strichartz estimate on time intervals
of length at most `s^{1/2}`. -/
theorem short_time_strichartz {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (T₀ : ℝ) {p q : ℝ≥0∞}
    (hpq : IsAdmissible p q) : ∃ K : ℝ≥0, ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ)
    (X : ℝ → ℝ → FEConfig) (u : HPlane → ℂ) (s a b : ℝ), 0 < T → T ≤ T₀ →
    IsSmoothDP lam T S A φ X → IsCaloricTemporal T S A → (∀ x, A.divX 0 S x = 0) →
    HinfPath T u → s ∈ Ioc 0 S → 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ s ^ (1 / 2 : ℝ) →
    mixedNorm (Ioo a b) p q u ≤ K * ((⨆ t ∈ Icc a b, scaledNormLe (A.slice t s) s 1 (sl u t)) +
      ∫⁻ t in Ioo a b, eLpNorm (sl (paraOp (A.atS s) u) t) 2 volume) := by
  obtain ⟨C, hC⟩ := classical_strichartz hpq
  exact paralin_short_time_of_free hlam hS T₀ C hC

end Magnetic
