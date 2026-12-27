module

public import css_gwp.Conclusion.Defs
import css_gwp.Conclusion.Approximation
import css_gwp.Conclusion.DeTurck
import css_gwp.Difference.Uniqueness
import css_gwp.Continuation.Continuation.Config

/-!
# Section 11: the main theorem

`global_wellposedness_main` collects the parts of Theorem 1.2 (`thm:gwp`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- The proof of Theorem 1.2: Theorem 11.1 in DeTurck gauge, Theorem 10.8 for the uniqueness, and
the conservation laws. The statement is the one of `global_wellposedness` in
`Solution.lean`. -/
theorem global_wellposedness_main {lam : ℝ} (hlam : 0 < lam) :
    (∀ X₀ : FEConfig, X₀.IsCoulomb →
      ∃ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X ∧ (X 0).Equiv X₀) ∧
    (∀ X X' : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X → IsSolutionDT lam (Ici 0) X' →
      (X 0).IsCoulomb → (X 0).Equiv (X' 0) → ∀ t ≥ 0, (X t).Equiv (X' t)) ∧
    (∀ S : FEConfig → ℝ → FEConfig,
      (∀ X₀ : FEConfig, X₀.IsCoulomb → IsSolutionDT lam (Ici 0) (S X₀) ∧ (S X₀ 0).Equiv X₀) →
      ∀ T > 0, ∀ X₀ : FEConfig, X₀.IsCoulomb →
        TendstoUniformlyOn S (S X₀) (𝓝[{Y | Y.IsCoulomb}] X₀) (Icc 0 T)) ∧
    (∀ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X → (X 0).IsCoulomb → ∀ t ≥ 0,
      (X t).higgsEnergy lam = (X 0).higgsEnergy lam ∧ (X t).degree = (X 0).degree) := by
  refine ⟨fun X₀ hc => ?_, fun X X' h h' _ h0 => unconditional_uniqueness_global h h' h0,
    fun S hS T hT X₀ hc => ?_, fun X h hc => solutionDT_conserved hlam h hc⟩
  · obtain ⟨X, h1, h2, -⟩ := exists_solutionDT hlam hc
    exact ⟨X, h1, h2⟩
  rw [tendstoUniformlyOn_iff_seq_tendstoUniformlyOn]
  intro u hu
  obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
  obtain ⟨m, hm⟩ := eventually_atTop.1 hu2
  have key := solutionDT_continuous hlam hT (X := fun n => S (u (n + m))) (Y := S X₀)
    (fun n => (hS _ (hm _ (Nat.le_add_left _ _))).1.mono_Icc) (hS X₀ hc).1.mono_Icc
    (fun n => (hm _ (Nat.le_add_left m n)).congr (hS _ (hm _ (Nat.le_add_left _ _))).2.1)
    (hc.congr (hS X₀ hc).2.1) ?_
  · rw [EMetric.tendstoUniformlyOn_iff] at key ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (key ε hε)
    filter_upwards [eventually_ge_atTop (N + m)] with n hn t ht
    have := hN (n - m) (by omega) t ht
    rwa [Nat.sub_add_cancel (by omega)] at this
  · rw [tendsto_iff_edist_tendsto_0]
    exact (((tendsto_add_atTop_iff_nat m).2 (tendsto_iff_edist_tendsto_0.1 hu1))).congr fun n =>
      (edist_congr_equiv (hS _ (hm _ (Nat.le_add_left m n))).2 (hS X₀ hc).2).symm

end Magnetic
