module

public import css_gwp.Magnetic.LinearDefs

/-!
# Definitions for Section 3 ("Geometric Littlewood–Paley theory") of the paper

Finite-energy configurations `FEConfig` and their energy `FEConfig.higgsEnergy` are in
`css_gwp.Basic`.

* `MemE ε lam S X`: the neighbourhood `𝔈(S)` of the paper, with its constant `ε` made explicit.
* `IsCaloricFlow S X A φ`: `(A, φ)` solves the covariant heat equation in caloric gauge on
  `(0, S) × ℝ²`, classically for `s > 0`, with initial data `X` attained in the energy class.
* `SlowlyVarying`, `IsEnvelope`, `maxEnv`: frequency envelopes.

The conventions are those of `css_gwp.Magnetic.Defs`. In caloric gauge the curl free part of `A`
does not depend on `s`, so it is not smoothed: a solution with general data in `𝔈` is smooth for
`s > 0` only after an `s`-independent gauge transformation. `IsCaloricFlow` describes the smooth
representative.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

/-- The neighbourhood `𝔈(S) = {1 + E_AH[A, φ] + ‖∇G‖² < ε S⁻¹}` of the space of finite-energy
configurations. -/
def MemE (ε lam S : ℝ) (X : FEConfig) : Prop :=
  1 + X.higgsEnergy lam + ∑ j, eLpNorm (X.dG j) 2 volume ^ 2 < ENNReal.ofReal (ε / S)

/-! ### The covariant heat equation in caloric gauge -/

/-- The charge density `½(1 - |φ|²)` on heat-time × space. -/
def chargeField (φ : HPlane → ℂ) (z : HPlane) : ℝ := (1 - ‖φ z‖ ^ 2) / 2

/-- The Gauss tension field `G = ½(1 - |φ|²) - F₁₂` on heat-time × space. -/
def gaussField (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) : HPlane → ℝ :=
  gaussTension φ (magField A)

/-- `(A, φ)` solves the covariant heat equation
`(𝐃_s - 𝐃^ℓ 𝐃_ℓ) φ = 0`, `F_{sj} = ∂^ℓ F_{ℓj}` in caloric gauge `A_s = 0` on `(0, S) × ℝ²`. It is
smooth for `s > 0`, and attains the finite-energy data `X` as `s → 0⁺` in the energy class:
`F₁₂ ∈ L²_{s,x}` and `𝐃φ ∈ L^∞_s L²_x`, and `A`, `φ`, `F₁₂`, `𝐃φ` converge to their data locally. -/
structure IsCaloricFlow (S : ℝ) (X : FEConfig) (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) :
    Prop where
  ym : IsYMHeatFlow S A
  caloric : IsCaloric S A
  smooth : ContDiffOn ℝ ∞ φ (slab S)
  eq : ∀ z ∈ slab S, parOp A φ z = 0
  mag : HasMagneticData S A X.F
  trace_a : ∀ k, HasTrace 1 (fun z => A z (ex k)) (X.a k)
  trace_φ : HasTrace 2 φ X.φ
  trace_Dφ : ∀ j, HasTrace 2 (covD A (ex j) φ) (X.Dφ j)
  bound_Dφ : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ j,
    eLpNorm (fun x : Plane => covD A (ex j) φ (s, x)) 2 volume ≤ M

/-! ### Frequency envelopes -/

/-- `c` is slowly varying on `(0, S]`:
`c(s) ≤ max {(s'/s)^{1/1000}, (s/s')^{1/1000}} c(s')`. -/
def SlowlyVarying (S : ℝ) (c : ℝ → ℝ≥0∞) : Prop :=
  ∀ s ∈ Ioc 0 S, ∀ s' ∈ Ioc 0 S,
    c s ≤ ENNReal.ofReal (max ((s' / s) ^ (1 / 1000 : ℝ)) ((s / s') ^ (1 / 1000 : ℝ))) * c s'

/-- `c` is an envelope for `f` on `(0, S]`: it is finite, slowly varying, and lies above `f`. -/
structure IsEnvelope (S : ℝ) (c f : ℝ → ℝ≥0∞) : Prop where
  finite : ∀ s ∈ Ioc 0 S, c s ≠ ⊤
  slow : SlowlyVarying S c
  under : ∀ s ∈ Ioc 0 S, f s ≤ c s

/-- The least slowly varying function above `f`:
`sup_{s'' ∈ (0, S]} min {(s''/s)^{1/1000}, (s/s'')^{1/1000}} f(s'')`. -/
def maxEnv (S : ℝ) (f : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioc 0 S,
    ENNReal.ofReal (min ((r / s) ^ (1 / 1000 : ℝ)) ((s / r) ^ (1 / 1000 : ℝ))) * f r

end Magnetic
