module

public import css_gwp.Caloric.ExtDefs
public import css_gwp.Magnetic.Covariant.Iterated

/-!
# Definitions for Appendix A ("Conservation laws") of the paper

Space-time is `HPlane = ℝ × ℝ²` with coordinates `(t, x)`: the first coordinate, which is heat-time
in Sections 2 and 3, is here the time of the Chern–Simons–Schrödinger equation, so `es = ∂_t`,
`covD A es φ = 𝐃_t φ` and `curv A es (ex j) = F_{tj}`. The symbol `eps`, the degree
`FEConfig.degree` and its density `FEConfig.vort` are in `css_gwp.Basic`.

* `current A φ v = Im(φ̄ 𝐃_v φ)`: the charge current.
* `SolvesCSS lam A φ z`: the equation (CSS) holds at the point `z`. No gauge condition is imposed.
* `energyDensity`, `vorticity`: the energy density and the vorticity `ε_{jk} ∂^j (A^k + Im(φ̄ 𝐃^k φ))`.
* `covEnergy N A φ`: the covariant energy `𝓔^N[A, φ]` of order `N` of a smooth configuration on `ℝ²`.
* `IsSmoothSolution lam T A φ X`: smooth solutions of (CSS) on `[0, T] × ℝ²` (`def:smooth-1`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The charge current `Im(φ̄ 𝐃_v φ)`. -/
def current (A : E → E →L[ℝ] ℝ) (φ : E → ℂ) (v : E) (x : E) : ℝ :=
  (conj (φ x) * covD A v φ x).im

/-- The energy density `½ (|𝐃φ|² + |F₁₂|² + (lam/4) (1 - |φ|²)²)`, with `𝐃 = (𝐃_{d 0}, 𝐃_{d 1})`. -/
def energyDensity (lam : ℝ) (A : E → E →L[ℝ] ℝ) (d : Fin 2 → E) (φ : E → ℂ) (x : E) : ℝ :=
  (∑ j, ‖covD A (d j) φ x‖ ^ 2 + curv A (d 0) (d 1) x ^ 2 + lam / 4 * (1 - ‖φ x‖ ^ 2) ^ 2) / 2

/-- The vorticity `ω(A, φ) = ε_{jk} ∂^j (A^k + Im(φ̄ 𝐃^k φ))`. -/
def vorticity (A : E → E →L[ℝ] ℝ) (d : Fin 2 → E) (φ : E → ℂ) (x : E) : ℝ :=
  ∑ j, ∑ k, eps j k * fderiv ℝ (fun y => A y (d k) + current A φ (d k) y) x (d j)

end General

/-- The Chern–Simons–Schrödinger equation (CSS) at the point `z = (t, x)`:
`(i𝐃_t + 𝐃^j 𝐃_j + (lam/2)(1 - |φ|²)) φ = 0` and
`F_{tj} = -ε_{jk} (Im(φ̄ 𝐃^k φ) + ∂^ℓ F_ℓ^k)`. -/
structure SolvesCSS (lam : ℝ) (A : HConn) (φ : HPlane → ℂ) (z : HPlane) : Prop where
  schrodinger : Complex.I * covD A es φ z + covLap A ex φ z +
    ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * φ z = 0
  ampere : ∀ j, curv A es (ex j) z =
    -∑ k, eps j k * (current A φ (ex k) z + ∑ l, fderiv ℝ (curv A (ex l) (ex k)) z (ex l))

/-! ### Smooth solutions -/

/-- The covariant energy
`𝓔^N[A, φ] = ‖1 - |φ|²‖²_{L²} + ‖G‖²_{H^N} + ∑_{n=1}^N ‖𝐃^{(n)} φ‖²_{L²}`
of a smooth configuration on `ℝ²`. -/
def covEnergy (N : ℕ) (A : Plane → Plane →L[ℝ] ℝ) (φ : Plane → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => 1 - ‖φ x‖ ^ 2) 2 volume ^ 2 +
    ∑ n ∈ Finset.range (N + 1), gradNorm n 2 (gaussTension φ (curv A (e 0) (e 1))) ^ 2 +
    ∑ n ∈ Finset.Icc 1 N, jetNorm (fun J => iterCovD A e J φ) n 2 ^ 2

/-- The directions `∂_t` (for `none`) and `∂_j` (for `some j`) of space-time. -/
def etx : Option (Fin 2) → HPlane
  | none => es
  | some j => ex j

/-- `f ∈ C^∞_t H^∞_x` on `(0, T) × ℝ²`: every derivative in `t` and `x` is bounded in `L²_x`,
uniformly in `t`. -/
def BoundedHinf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ) (f : HPlane → F) :
    Prop :=
  ∀ J : List (Option (Fin 2)), ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Ioo 0 T,
    eLpNorm (fun x : Plane => iterD etx J f (t, x)) 2 volume ≤ M

/-- `(A, φ)` is a smooth solution of (CSS) on `[0, T] × ℝ²`, with time slices `X t = (A_x(t), φ(t))`:
the slices are smooth configurations with covariant energies of every order bounded uniformly in `t`,
they form a continuous path in `𝔈`, `A_t` and `∇A_x` belong to `C^∞_t H^∞_x`, and `φ` is smooth on
`[0, T] × ℝ²`. -/
structure IsSmoothSolution (lam T : ℝ) (A : HConn) (φ : HPlane → ℂ) (X : ℝ → FEConfig) :
    Prop where
  smooth_A : ContDiffOn ℝ ∞ A (Icc 0 T ×ˢ univ)
  smooth_φ : ContDiffOn ℝ ∞ φ (Icc 0 T ×ˢ univ)
  eq : ∀ z ∈ slab T, SolvesCSS lam A φ z
  slice_a : ∀ t ∈ Icc 0 T, ∀ k, (X t).a k = fun x => A (t, x) (ex k)
  slice_φ : ∀ t ∈ Icc 0 T, (X t).φ = fun x => φ (t, x)
  smooth_slice : ∀ t ∈ Icc 0 T, IsSmoothConfig (X t)
  energy : ∀ N, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Icc 0 T,
    covEnergy N (sliceA A t) (fun x => φ (t, x)) ≤ M
  continuous : ∀ t ∈ Icc 0 T, Tendsto (fun s => distE (X s) (X t)) (𝓝[Icc 0 T] t) (𝓝 0)
  potential_t : BoundedHinf T fun z => A z es
  potential_x : ∀ j k, BoundedHinf T fun z => fderiv ℝ (fun w => A w (ex k)) z (ex j)

end Magnetic
