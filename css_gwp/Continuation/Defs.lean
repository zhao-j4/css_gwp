module

public import css_gwp.Picard.Defs

/-!
# Definitions for Section 4 ("Continuation of smooth solutions") of the paper

Smooth solutions are `IsSmoothSolution lam T A φ X` (`def:smooth-1`, file
`css_gwp.Conservation.Defs`), and `dtConn a` is the connection in DeTurck gauge with spatial part
`a` (file `css_gwp.Picard.Defs`).

* `chargeSq φ = ‖1 - |φ|²‖²_{L²}`, `gradSq n f = ‖∇^{(n)} f‖²_{L²}`, `covSq n A φ = ‖𝐃^{(n)} φ‖²_{L²}`: the
  squares of `L²` norms as real numbers, where `‖𝐃^{(n)} φ‖² = ∑_{|J| = n} ‖𝐃_J φ‖²`.
* `energySq N A φ`: the covariant energy `𝓔^N[A, φ]` built from these sums of squares. It is comparable
  with `covEnergy N A φ`, and unlike `covEnergy` it is differentiable along the flow.
* `controlParam A φ`: the control parameter `𝓒[A, φ]`.
* `gaussSize X = ‖G‖_{L^∞} + ‖G‖_{H¹}`.
* `slG A φ t`, `energyAt N A φ t`, `controlAt A φ t`: the values at the time `t`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic

/-- `‖1 - |φ|²‖²_{L²}`. -/
def chargeSq (φ : Plane → ℂ) : ℝ := ∫ x, (1 - ‖φ x‖ ^ 2) ^ 2

/-- `‖∇^{(n)} f‖²_{L²} = ∑_{|J| = n} ‖∂_J f‖²_{L²}`. -/
def gradSq (n : ℕ) (f : Plane → ℝ) : ℝ := ∑ J : Fin n → Fin 2, ∫ x, iterD e (List.ofFn J) f x ^ 2

/-- `‖𝐃^{(n)} φ‖²_{L²} = ∑_{|J| = n} ‖𝐃_J φ‖²_{L²}`. -/
def covSq (n : ℕ) (A : Plane → Plane →L[ℝ] ℝ) (φ : Plane → ℂ) : ℝ :=
  ∑ J : Fin n → Fin 2, ∫ x, ‖iterCovD A e (List.ofFn J) φ x‖ ^ 2

/-- The covariant energy
`𝓔^N[A, φ] = ‖1 - |φ|²‖²_{L²} + ∑_{n=0}^N ‖∇^{(n)} G‖²_{L²} + ∑_{n=1}^N ‖𝐃^{(n)} φ‖²_{L²}`. -/
def energySq (N : ℕ) (A : Plane → Plane →L[ℝ] ℝ) (φ : Plane → ℂ) : ℝ :=
  chargeSq φ + ∑ n ∈ Finset.range (N + 1), gradSq n (gaussTension φ (curv A (e 0) (e 1))) +
    ∑ n ∈ Finset.Icc 1 N, covSq n A φ

/-- The control parameter `𝓒[A, φ] = 1 + ‖G‖_{L^∞} + ‖𝐃φ‖²_{L²} + ‖φ‖²_{L^∞}`. -/
def controlParam (A : Plane → Plane →L[ℝ] ℝ) (φ : Plane → ℂ) : ℝ≥0∞ :=
  1 + eLpNorm (gaussTension φ (curv A (e 0) (e 1))) ⊤ volume +
    ∑ j, eLpNorm (covD A (e j) φ) 2 volume ^ 2 + eLpNorm φ ⊤ volume ^ 2

/-- `‖G‖_{L^∞} + ‖G‖_{L²} + ‖∇G‖_{L²}`. -/
def gaussSize (X : FEConfig) : ℝ≥0∞ :=
  eLpNorm X.G ⊤ volume + eLpNorm X.G 2 volume + ∑ j, eLpNorm (X.dG j) 2 volume

/-- The Gauss tension field on the time slice `t`. -/
def slG (A : HConn) (φ : HPlane → ℂ) (t : ℝ) : Plane → ℝ :=
  gaussTension (sl φ t) (curv (sliceA A t) (e 0) (e 1))

/-- The covariant energy `𝓔^N[A(t), φ(t)]`. -/
def energyAt (N : ℕ) (A : HConn) (φ : HPlane → ℂ) (t : ℝ) : ℝ :=
  energySq N (sliceA A t) (sl φ t)

/-- The control parameter `𝓒[A(t), φ(t)]`. -/
def controlAt (A : HConn) (φ : HPlane → ℂ) (t : ℝ) : ℝ≥0∞ := controlParam (sliceA A t) (sl φ t)

end Magnetic
