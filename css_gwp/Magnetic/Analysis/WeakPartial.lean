module

public import css_gwp.Magnetic.Defs

/-!
# Weak partial derivatives on `ℝ²`

`HasWeakPartial j f g` is `HasWeakDeriv univ (e j) f g`, stated with global local integrability.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

/-- `g = ∂_j f` in the sense of distributions on `ℝ²` (`f, g ∈ L¹_loc`). -/
def HasWeakPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 2) (f g : Plane → F) : Prop :=
  LocallyIntegrable f ∧ LocallyIntegrable g ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, fderiv ℝ ψ x (e j) • f x = -∫ x, ψ x • g x

theorem hasWeakPartial_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : Fin 2} {f g : Plane → F} :
    HasWeakPartial j f g ↔ HasWeakDeriv univ (e j) f g := by
  simp [HasWeakPartial, HasWeakDeriv, locallyIntegrableOn_univ]

end Magnetic
