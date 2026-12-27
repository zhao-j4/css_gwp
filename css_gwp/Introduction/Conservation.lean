module

public import css_gwp.Conservation.Defs
import css_gwp.Caloric.Energy
import css_gwp.Conservation.Conservation
import css_gwp.Conservation.Continuity
import css_gwp.Conservation.Degree

/-!
# The conservation laws for limits of smooth solutions

`conservation_of_limit`: conservation of energy and degree along limits of smooth solutions (the
conservation laws of Theorem 1.2).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The conservation laws of Theorem 1.2 for limits of smooth solutions. -/
theorem conservation_of_limit {lam T : ℝ} (hlam : 0 ≤ lam) {A : ℕ → HConn}
    {φ : ℕ → HPlane → ℂ} {Y : ℕ → ℝ → FEConfig} {X : ℝ → FEConfig}
    (hY : ∀ n, IsSmoothSolution lam T (A n) (φ n) (Y n))
    (hX : ∀ t ∈ Icc 0 T, Tendsto (fun n => distE (Y n t) (X t)) atTop (𝓝 0)) :
    ∀ t ∈ Icc 0 T, (X t).higgsEnergy lam = (X 0).higgsEnergy lam ∧
      (X t).degree = (X 0).degree := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  refine ⟨?_, ?_⟩
  · refine tendsto_nhds_unique (tendsto_higgsEnergy lam (hX t ht)) ?_
    refine (tendsto_higgsEnergy lam (hX 0 h0)).congr fun n => ?_
    exact (energy_conservation hlam (hY n) t ht).symm
  · refine tendsto_nhds_unique (tendsto_degree (hX t ht)) ?_
    refine (tendsto_degree (hX 0 h0)).congr fun n => ?_
    exact degree_conservation (hY n) 0 h0 t ht

end Magnetic
