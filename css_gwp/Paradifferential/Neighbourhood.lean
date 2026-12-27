module

public import css_gwp.Conservation.Defs
import css_gwp.Conservation.Conservation
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# The set `𝔈(S)` is invariant under (CSS)

The abelian Higgs energy is conserved and the Gauss tension field is transported, so the quantity
defining `𝔈(S)` does not depend on time.

## Main statements

* `IsSmoothSolution.memE_iff`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- The set `𝔈(S)` is invariant under the flow of (CSS), for every constant `ε`. -/
theorem IsSmoothSolution.memE_iff {lam T ε S : ℝ} (hlam : 0 ≤ lam) {A : HConn} {φ : HPlane → ℂ}
    {X : ℝ → FEConfig} (h : IsSmoothSolution lam T A φ X) :
    ∀ t ∈ Icc 0 T, MemE ε lam S (X t) ↔ MemE ε lam S (X 0) := by
  intro t ht
  have hG := h.gauss_eq t ht
  have hdG : ∀ j, (X t).dG j =ᵐ[volume] (X 0).dG j := by
    intro j
    have h1 : HasWeakDeriv univ (e j) (X t).G ((X t).dG j) := (X t).weak_dG j
    have h2 : HasWeakDeriv univ (e j) (X 0).G ((X 0).dG j) := (X 0).weak_dG j
    have h3 := (h1.congr_ae (ae_restrict_of_ae hG) Filter.EventuallyEq.rfl).ae_unique
      isOpen_univ h2
    rwa [Measure.restrict_univ] at h3
  unfold MemE
  rw [energy_conservation hlam h t ht,
    Finset.sum_congr rfl fun j _ => by rw [eLpNorm_congr_ae (hdG j)]]

end Magnetic
