module

public import css_gwp.Conclusion.Defs
public import css_gwp.Introduction.Topology
public import css_gwp.Caloric.ExtDefs

/-!
# Finite-energy solutions in caloric-temporal gauge

The equations (dP-CSS) in caloric-temporal gauge for a path in the space `𝓔¹([0, S])` of caloric
extensions, in the sense of distributions.

* `CaloricExt.ContinuousE1 I E`: the path `E` is continuous on `I`, for the topology of
  `𝓔¹([0, S])`.
* `FEConfig.covPair`, `FEConfig.amperePair`: the right sides of (CSS), tested against a function
  of `x`.
* `IsSolutionCT lam S I E At`: finite-energy solutions in caloric-temporal gauge.
* `FEConfig.elecField`, `heatDivPot`, `FEConfig.elecPot`: the electric field and the electric
  potential which the equations associate with a finite-energy configuration.
* `IsReducedCT lam S I X`: the equation at `s = 0`, with the electric potential eliminated.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic

/-! ### Paths in the space of caloric extensions -/

/-- The path `E` is continuous on `I` with values in the space `𝓔¹([0, S])` of caloric extensions.
The topology (`def:dist-2`) is that of `dist_{𝓔¹}`, with any numbers of derivatives, together with
the `L^∞` norm of the Gauss tension field at `s = 0`. -/
def CaloricExt.ContinuousE1 {lam S : ℝ} (I : Set ℝ) (E : ℝ → CaloricExt lam S) : Prop :=
  ∀ N M : ℕ, ∀ t ∈ I, Tendsto (fun r => (E r).dist1 N M (E t) +
    eLpNorm (fun x => (E r).X.G x - (E t).X.G x) ⊤ volume) (𝓝[I] t) (𝓝 0)

/-! ### The equations -/

/-- `𝐃^j𝐃_jφ + (lam/2)(1 - |φ|²)φ` tested against `ψ`, where one derivative of `𝐃^j𝐃_jφ` is moved
to `ψ`: `∫ -∂_jψ 𝐃_jφ - i A_j 𝐃_jφ ψ + (lam/2)(1 - |φ|²) φ ψ dx`. -/
def FEConfig.covPair (lam : ℝ) (X : FEConfig) (ψ : Plane → ℝ) : ℂ :=
  ∫ x, ((∑ j, (-((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * X.Dφ j x -
      Complex.I * (X.a j x : ℂ) * X.Dφ j x * (ψ x : ℂ))) +
    ((lam / 2 * (1 - ‖X.φ x‖ ^ 2) : ℝ) : ℂ) * X.φ x * (ψ x : ℂ))

/-- `-ε_{jk} (Im(φ̄ 𝐃^kφ) + ∂^ℓF_ℓ^k) = -ε_{jk} Im(φ̄ 𝐃^kφ) - ∂_jF₁₂`, the right side of Ampère's
law for `F_{tj}`, tested against `ψ`. -/
def FEConfig.amperePair (X : FEConfig) (j : Fin 2) (ψ : Plane → ℝ) : ℝ :=
  ∫ x, (-(∑ k, eps j k * X.current k x) * ψ x + X.F x * fderiv ℝ ψ x (e j))

/-- The Laplacian of a function on the plane. -/
def planeLap (ψ : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ l, fderiv ℝ (fun y => fderiv ℝ ψ y (e l)) x (e l)

/-- **Finite-energy solutions of (CSS) in caloric-temporal gauge** on `I × ℝ² × [0, S]`:
distributional solutions of (dP-CSS) for which `(A_x, φ)` is a continuous path in the space
`𝓔¹([0, S])` of caloric extensions.

For each `t` the caloric extension `E t` is `(A_x(t), φ(t))`, in the caloric gauge `A_s = 0`. So it
solves the heat equations `(𝐃_s - 𝐃^ℓ𝐃_ℓ)φ = 0` and `F_{sj} = ∂^ℓF_{ℓj}` of (dP-CSS). The electric
potential `A_t = At t s` is in `L²_x`, and continuous in `(t, s)` for the weak topology. The
remaining conditions are

* `temporal`: the temporal gauge `A_t = 0` at `s = S`;
* `heat_t`: `F_{st} = ∂^ℓF_{ℓt}`, that is, `∂_sA_t = ΔA_t - ∂_t∂^ℓA_ℓ`, in the sense of
  distributions on `I × (0, S) × ℝ²`, with the test functions `a(t) b(s) ψ(x)`;
* `schrodinger`: `(i𝐃_t + 𝐃^j𝐃_j + (lam/2)(1 - |φ|²))φ = 0` at `s = 0`;
* `ampere`: `∂_tA_j - ∂_jA_t = -ε_{jk}(Im(φ̄ 𝐃^kφ) + ∂^ℓF_ℓ^k)` at `s = 0`.

The last two are tested against functions of `x`. The convention is `𝐃 = ∂ - iA`. -/
structure IsSolutionCT (lam S : ℝ) (I : Set ℝ) (E : ℝ → CaloricExt lam S)
    (At : ℝ → ℝ → Plane → ℝ) : Prop where
  continuous : CaloricExt.ContinuousE1 I E
  memLp : ∀ t ∈ I, ∀ s ∈ Icc 0 S, MemLp (At t s) 2 volume
  weak_continuous : ∀ ψ : Plane → ℝ, MemLp ψ 2 volume →
    ContinuousOn (fun p : ℝ × ℝ => ∫ x, At p.1 p.2 x * ψ x) (I ×ˢ Icc 0 S)
  temporal : ∀ t ∈ I, At t S =ᵐ[volume] 0
  heat_t : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ interior I →
    ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ Ioo 0 S →
    ∫ t, ∫ s, (a t * deriv b s * (∫ x, At t s x * ψ x) +
      a t * b s * (∫ x, At t s x * planeLap ψ x) -
      deriv a t * b s * ∑ l, ∫ x, (E t).conn s l x * fderiv ℝ ψ x (e l)) = 0
  schrodinger : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ t ∈ interior I,
    HasDerivAt (fun r => ∫ x, (E r).X.φ x * (ψ x : ℂ))
      (Complex.I * ((E t).X.covPair lam ψ + ∫ x, (At t 0 x : ℂ) * (E t).X.φ x * (ψ x : ℂ))) t
  ampere : ∀ j, ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ t ∈ interior I,
    HasDerivAt (fun r => ∫ x, (E r).X.a j x * ψ x)
      ((E t).X.amperePair j ψ - ∫ x, At t 0 x * fderiv ℝ ψ x (e j)) t

/-! ### The electric potential -/

/-- The electric field `F_{tj}` at `s = 0` of a solution with values `X(t) = X`, by Ampère's law and
`∂_jF₁₂ = -(Re(φ̄𝐃_jφ) + ∂_jG)`: `-ε_{jk} Im(φ̄ 𝐃^kφ) + Re(φ̄ 𝐃_jφ) + ∂_jG`. -/
def FEConfig.elecField (X : FEConfig) (j : Fin 2) (x : Plane) : ℝ :=
  -(∑ k, eps j k * X.current k x) + (conj (X.φ x) * X.Dφ j x).re + X.dG j x

/-- `∫_s^S ∂^j e^{rΔ} f_j dr`. -/
def heatDivPot (S s : ℝ) (f : Fin 2 → Plane → ℝ) (x : Plane) : ℝ :=
  ∫ r in s..S, ∑ j, fderiv ℝ (heat r (f j)) x (e j)

/-- The electric potential `A_t(s) = ∫_s^S ∂^jF_{tj}(r) dr` in caloric-temporal gauge, with
`F_{tj}(r) = e^{rΔ}F_{tj}(0)`. -/
def FEConfig.elecPot (S s : ℝ) (X : FEConfig) : Plane → ℝ := heatDivPot S s X.elecField

/-- The equations at `s = 0` of a finite-energy solution in caloric-temporal gauge, where the
electric potential is the function `FEConfig.elecPot` of `X(t)`. -/
structure IsReducedCT (lam S : ℝ) (I : Set ℝ) (X : ℝ → FEConfig) : Prop where
  continuousOn : ContinuousOn X I
  schrodinger : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ t ∈ interior I,
    HasDerivAt (fun r => ∫ x, (X r).φ x * (ψ x : ℂ)) (Complex.I * ((X t).covPair lam ψ +
      ∫ x, ((X t).elecPot S 0 x : ℂ) * (X t).φ x * (ψ x : ℂ))) t
  ampere : ∀ j, ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ t ∈ interior I,
    HasDerivAt (fun r => ∫ x, (X r).a j x * ψ x)
      ((∫ x, (X t).elecField j x * ψ x) - ∫ x, (X t).elecPot S 0 x * fderiv ℝ ψ x (e j)) t

end Magnetic
