module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Analysis.WeakDeriv
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Classical covariant derivatives are weak covariant derivatives

For smooth `A` and `Φ` on `ℝ²`, the family `J ↦ 𝐃_J Φ` is a covariant jet of every order.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- Smooth fields form covariant jets: the classical iterated covariant derivatives `𝐃_J Φ` of
smooth `A`, `Φ` are its weak covariant derivatives, up to any order `N`. -/
theorem isCovJet_of_contDiff {A : Plane → Plane →L[ℝ] ℝ} {Φ : Plane → ℂ} (hA : ContDiff ℝ ∞ A)
    (hΦ : ContDiff ℝ ∞ Φ) (N : ℕ) : IsCovJet A N Φ (fun J => iterCovD A e J Φ) := by
  refine ⟨rfl, fun j J _ => ?_⟩
  have hf : ContDiff ℝ ∞ (iterCovD A e J Φ) :=
    contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ hA.contDiffOn hΦ.contDiffOn e J)
  have hAv : Continuous fun x => (A x (e j) : ℂ) :=
    Complex.continuous_ofReal.comp (hA.continuous.clm_apply continuous_const)
  refine ⟨(hAv.mul hf.continuous).locallyIntegrable.locallyIntegrableOn _, ?_⟩
  refine (hasWeakDeriv_of_contDiffOn isOpen_univ (hf.of_le (by exact_mod_cast le_top)).contDiffOn
    (e j)).congr_right MeasurableSet.univ fun x _ => ?_
  simp only [iterCovD, covD]
  ring

end Magnetic
