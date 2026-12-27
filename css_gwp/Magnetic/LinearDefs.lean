module

public import css_gwp.Magnetic.Defs

/-!
# Definitions for the linear theory of Section 2.1

Weak divergence and curl of a vector field on `ℝ²`, the inverse Laplacian, and solutions of the
heat equation in the sense of distributions up to the initial time.

* Potentials: `IsInvLapDiv A φ` says `φ = Δ⁻¹ ∂^ℓ A_ℓ` and `IsInvLapCurl A ψ` says `ψ = Δ⁻¹ F₁₂`,
  both in the sense `Δφ = ∂^ℓ A_ℓ`, `Δψ = ∂₁A₂ - ∂₂A₁` of distributions. These make sense for
  every locally integrable `A`.
* Integrals: `invLap f` is the convolution of `f` with `(2π)⁻¹ log |x|`, and `gradInvLap k f` is the
  convolution of `f` with `∂_k (2π)⁻¹ log |x| = x_k / (2π |x|²)`, the Biot–Savart kernel.
* The heat equation: `IsHeatSolution S Φ₀ N Φ` says `(∂_s - Δ) Φ = N` on `[0, S) × ℝ²` with
  `Φ|_{s=0} = Φ₀`, in the sense of distributions, tested with functions that need not vanish at
  `s = 0`. `GaussGrowth` is Tychonoff's growth condition.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

/-! ### Divergence, curl and the inverse Laplacian -/

/-- `∂^ℓ A_ℓ = D` on `ℝ²` in the sense of distributions, with `D ∈ L¹_loc`. -/
def HasWeakDiv (A : Fin 2 → Plane → ℝ) (D : Plane → ℝ) : Prop :=
  LocallyIntegrable D ∧ ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    ∫ x, (fderiv ℝ η x (e 0) * A 0 x + fderiv ℝ η x (e 1) * A 1 x) = -∫ x, η x * D x

/-- `∂₁ A₂ - ∂₂ A₁ = F` on `ℝ²` in the sense of distributions, with `F ∈ L¹_loc`. -/
def HasWeakCurl (A : Fin 2 → Plane → ℝ) (F : Plane → ℝ) : Prop :=
  LocallyIntegrable F ∧ ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    ∫ x, (fderiv ℝ η x (e 0) * A 1 x - fderiv ℝ η x (e 1) * A 0 x) = -∫ x, η x * F x

/-- `φ = Δ⁻¹ ∂^ℓ A_ℓ`, i.e. `Δφ = ∂^ℓ A_ℓ` on `ℝ²` in the sense of distributions. -/
def IsInvLapDiv (A : Fin 2 → Plane → ℝ) (φ : Plane → ℝ) : Prop :=
  LocallyIntegrable φ ∧ ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    ∫ x, φ x * lap e η x = -∫ x, (fderiv ℝ η x (e 0) * A 0 x + fderiv ℝ η x (e 1) * A 1 x)

/-- `ψ = Δ⁻¹ F₁₂` with `F₁₂ = ∂₁ A₂ - ∂₂ A₁`, i.e. `Δψ = ∂₁ A₂ - ∂₂ A₁` on `ℝ²` in the sense of
distributions. -/
def IsInvLapCurl (A : Fin 2 → Plane → ℝ) (ψ : Plane → ℝ) : Prop :=
  LocallyIntegrable ψ ∧ ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    ∫ x, ψ x * lap e η x = -∫ x, (fderiv ℝ η x (e 0) * A 1 x - fderiv ℝ η x (e 1) * A 0 x)

/-- The fundamental solution `(2π)⁻¹ log |x|` of the Laplacian on `ℝ²`. -/
def newtonKernel (x : Plane) : ℝ := (2 * Real.pi)⁻¹ * Real.log ‖x‖

/-- Its derivative `∂_k (2π)⁻¹ log |x| = x_k / (2π |x|²)`, the Biot–Savart kernel. -/
def newtonGrad (k : Fin 2) (x : Plane) : ℝ := (2 * Real.pi)⁻¹ * (x k / ‖x‖ ^ 2)

/-- The integral operator `Δ⁻¹ f = (2π)⁻¹ log |·| * f`. -/
def invLap (f : Plane → ℝ) (x : Plane) : ℝ := ∫ y, newtonKernel (x - y) * f y

/-- The integral operator `∂_k Δ⁻¹ f = (2π)⁻¹ (x_k / |x|²) * f`. -/
def gradInvLap (k : Fin 2) (f : Plane → ℝ) (x : Plane) : ℝ := ∫ y, newtonGrad k (x - y) * f y

/-! ### The heat equation in the sense of distributions -/

/-- `U ∈ L¹_loc([0, S) × ℝ²)`: `U` is integrable on `(0, T) × K` for all `T < S` and compact `K`. -/
def LocIntegrableToZero (S : ℝ) (U : HPlane → ℂ) : Prop :=
  ∀ T < S, ∀ K : Set Plane, IsCompact K → IntegrableOn U (Ioo 0 T ×ˢ K)

/-- `Φ` solves `(∂_s - Δ) Φ = N` on `[0, S) × ℝ²` with initial data `Φ|_{s=0} = Φ₀`, in the sense of
distributions: for every test function `η` supported in `s < S`,
`∫₀^S ∫ Φ (-∂_s - Δ) η dx ds = ∫ Φ₀ η(0) dx + ∫₀^S ∫ N η dx ds`. -/
structure IsHeatSolution (S : ℝ) (Φ₀ : Plane → ℂ) (N Φ : HPlane → ℂ) : Prop where
  data : LocallyIntegrable Φ₀
  forcing : LocIntegrableToZero S N
  sol : LocIntegrableToZero S Φ
  eq : ∀ η : HPlane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Iio S ×ˢ univ →
    ∫ z in slab S, (-fderiv ℝ η z es - lap ex η z) • Φ z =
      (∫ x, η (0, x) • Φ₀ x) + ∫ z in slab S, η z • N z

/-- Tychonoff's growth condition on `(0, S) × ℝ²`, in the integrated sense
`∫₀^S ∫ e^{-c|x|²} |U| dx ds < ∞` for some `c`. -/
def GaussGrowth (S : ℝ) (U : HPlane → ℂ) : Prop :=
  ∃ c : ℝ, ∫⁻ z in slab S, ENNReal.ofReal (Real.exp (-c * ‖z.2‖ ^ 2)) * ‖U z‖ₑ < ⊤

/-- The heat Duhamel integral `((∂_s - Δ)⁻¹ N)(s) = ∫₀^s e^{(s-s')Δ} N(s') ds'`. -/
def duhamel (N : HPlane → ℂ) (z : HPlane) : ℂ :=
  ∫ s' in Ioo 0 z.1, heat (z.1 - s') (fun y => N (s', y)) z.2

end Magnetic
