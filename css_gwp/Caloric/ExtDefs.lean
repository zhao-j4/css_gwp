module

public import css_gwp.Caloric.MetricDefs

/-!
# Caloric extensions of general finite-energy configurations: definitions

In caloric gauge the curl free part of `A` does not depend on `s`, so the extension of a general
configuration in `𝔈(S)` is not smooth for `s > 0`. It is smooth after an `s`-independent gauge
transformation `e^{iχ}` with `∇χ ∈ L⁴ ∩ Ḣ¹`.

* `Gauge`: such a gauge function `χ`, bundled with its weak derivatives.
* `IsGaugeTransform g Y X`: `X = (A_Y + ∇χ, e^{iχ} φ_Y)`.
* `CaloricExt lam S`: the `𝔈`-caloric extension of a configuration `X ∈ 𝔈(S)`, that is, a smooth
  extension `(B, ψ)` of a configuration `Y` together with a gauge transformation from `Y` to `X`.
  Its fields are `conn`, `scalar`, the covariant derivatives `jet J = 𝐃_J φ`, and `mag = F₁₂`.
* `CaloricExt.jetDiff`, `CaloricExt.dist1`: the metric on caloric extensions (`def:dist-2`).
* `CaloricExt.IsSlice`: the time slices of an extension.
* `IsSmoothConfig`: the class `𝔈^∞` of smooth configurations.
* `heatConn a`: the solution `A(s) = e^{sΔ} a`, `A_s = 0` of the Yang–Mills heat flow with
  divergence free data `a`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

/-! ### Gauge transformations -/

/-- A gauge function `χ` with `∇χ ∈ L⁴ ∩ Ḣ¹`, with its weak derivatives `dχ k = ∂_k χ` and
`ddχ j k = ∂_j ∂_k χ`. -/
structure Gauge where
  /-- The gauge function. -/
  χ : Plane → ℝ
  /-- `dχ k = ∂_k χ`. -/
  dχ : Fin 2 → Plane → ℝ
  /-- `ddχ j k = ∂_j ∂_k χ`. -/
  ddχ : Fin 2 → Fin 2 → Plane → ℝ
  weak_d : ∀ k, HasWeakDeriv univ (e k) χ (dχ k)
  weak_dd : ∀ j k, HasWeakDeriv univ (e j) (dχ k) (ddχ j k)
  memLp_d : ∀ k, MemLp (dχ k) 4 volume
  memLp_dd : ∀ j k, MemLp (ddχ j k) 2 volume

/-- The phase `e^{iχ}`. -/
def Gauge.phase (g : Gauge) (x : Plane) : ℂ := Complex.exp (Complex.I * (g.χ x : ℂ))

/-- `X = (A_Y + ∇χ, e^{iχ} φ_Y)`. -/
structure IsGaugeTransform (g : Gauge) (Y X : FEConfig) : Prop where
  a : ∀ k, X.a k =ᵐ[volume] fun x => Y.a k x + g.dχ k x
  scalar : X.φ =ᵐ[volume] fun x => g.phase x * Y.φ x

/-! ### Caloric extensions -/

/-- The `𝔈`-caloric extension of the configuration `X ∈ 𝔈(S)` to `[0, S] × ℝ²`: the solution of the
covariant heat equation in caloric gauge with data `X`, written as the gauge transform by the
`s`-independent phase `e^{iχ}` of a solution `(B, ψ)` that is smooth for `s > 0`. -/
structure CaloricExt (lam S : ℝ) where
  /-- The initial data. -/
  X : FEConfig
  /-- The gauge transformation. -/
  g : Gauge
  /-- The initial data of the smooth representative. -/
  Y : FEConfig
  /-- The connection of the smooth representative. -/
  B : HConn
  /-- The scalar field of the smooth representative. -/
  ψ : HPlane → ℂ
  smoothExt : IsSmoothExt lam S Y B ψ
  gauge : IsGaugeTransform g Y X

namespace CaloricExt

variable {lam S : ℝ}

/-- The magnetic potential `A_k(s)`. -/
def conn (E : CaloricExt lam S) (s : ℝ) (k : Fin 2) (x : Plane) : ℝ :=
  E.B (s, x) (ex k) + E.g.dχ k x

/-- The scalar field `φ(s)`. -/
def scalar (E : CaloricExt lam S) (s : ℝ) (x : Plane) : ℂ := E.g.phase x * E.ψ (s, x)

/-- The covariant derivatives `𝐃_J φ(s)`. -/
def jet (E : CaloricExt lam S) (J : List (Fin 2)) (s : ℝ) (x : Plane) : ℂ :=
  E.g.phase x * iterCovD E.B ex J E.ψ (s, x)

/-- The magnetic field `F₁₂(s)`. -/
def mag (E : CaloricExt lam S) (s : ℝ) (x : Plane) : ℝ := magField E.B (s, x)

/-- `‖δ 𝐃^{(n)} φ(s)‖_{L^p_x}`, the sum over all words of length `n`. -/
def jetDiff (E E' : CaloricExt lam S) (n : ℕ) (p : ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ∑ J : Fin n → Fin 2,
    eLpNorm (fun x => E.jet (List.ofFn J) s x - E'.jet (List.ofFn J) s x) p volume

/-- `‖s^α δ(s^{1/2} 𝐃)^{(n)} φ(s)‖_{L^p_x}`. -/
def parDiff (E E' : CaloricExt lam S) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (α + n / 2)) * E.jetDiff E' n p s

/-- The metric `dist_{𝓔¹([0, S])}` on caloric extensions, with `N` and `M` covariant derivatives
in place of `2026` and `100`. -/
def dist1 (N M : ℕ) (E E' : CaloricExt lam S) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (N + 1), scaleNorm (Ioo 0 S) 2 (E.parDiff E' (-(1 / 2)) (m + 2) 2) +
    distG E.X E'.X + ∑ m ∈ Finset.range (M + 1), E.jetDiff E' (m + 1) 2 S + distA E.X E'.X +
    eLpNorm (fun x => E.scalar S x - E'.scalar S x) ⊤ volume

/-- The finite-energy configuration `Z` is the time slice `(A(s), φ(s))`. -/
structure IsSlice (E : CaloricExt lam S) (s : ℝ) (Z : FEConfig) : Prop where
  a : ∀ k, Z.a k = E.conn s k
  scalar : Z.φ = E.scalar s
  da : ∀ j k, Z.da j k =
    fun x => fderiv ℝ (fun z => E.B z (ex k)) (s, x) (ex j) + E.g.ddχ j k x
  Dφ : ∀ j, Z.Dφ j = E.jet [j] s
  dG : ∀ j, Z.dG j = fun x => fderiv ℝ (gaussField E.B E.ψ) (s, x) (ex j)

/-- The frequency envelope constructed in the paper. -/
def env (E : CaloricExt lam S) (s : ℝ) : ℝ≥0∞ := freqEnv lam S E.Y E.B E.ψ s

end CaloricExt

/-! ### Smooth configurations -/

/-- The class `𝔈^∞` of smooth configurations: `𝐃^{(n)} 𝐃φ` and `∇^{(n)} F₁₂` are square integrable
for every `n`, in the sense of distributions. -/
structure IsSmoothConfig (X : FEConfig) : Prop where
  scalar : ∃ U : List (Fin 2) → Plane → ℂ, (∀ N, IsCovJet (Magnetic.conn X.a) N X.φ U) ∧
    ∀ J, J ≠ [] → MemLp (U J) 2 volume
  mag : ∃ V : List (Fin 2) → Plane → ℝ, V [] = X.F ∧
    (∀ j J, HasWeakDeriv univ (e j) (V J) (V (j :: J))) ∧ ∀ J, MemLp (V J) 2 volume

/-! ### The Yang–Mills heat flow in Coulomb gauge -/

/-- The connection with components `A_s = 0`, `A_k(s) = e^{sΔ} a_k`. -/
def heatConn (a : Fin 2 → Plane → ℝ) (z : HPlane) : HPlane →L[ℝ] ℝ :=
  ∑ k, heat z.1 (a k) z.2 •
    ((EuclideanSpace.proj k : Plane →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane))

/-- `sup_{0 < s < S} e^{-μ s} ∑_{m ≤ k} ‖(s^{1/2}∇)^{(m)} U(s)‖_{L^p}`, the norm in which the linear
covariant heat equation is solved by iteration. -/
def picardNorm (S μ : ℝ) (k : ℕ) (p : ℝ≥0∞) (U : HPlane → ℂ) : ℝ≥0∞ :=
  supNorm (Ioo 0 S) fun s =>
    ENNReal.ofReal (Real.exp (-(μ * s))) * ∑ m ∈ Finset.range (k + 1), parNorm 0 0 m p U s

/-- The lower order terms `-2i B^j ∂_j U - |B|² U` of the covariant heat operator, for `div B = 0`:
`parOp B U = ∂_s U - Δ U - picardSource B U` if `B_s = 0`. -/
def picardSource (B : HConn) (U : HPlane → ℂ) (z : HPlane) : ℂ :=
  ∑ j, (-(2 * Complex.I * (B z (ex j) : ℂ) * fderiv ℝ U z (ex j)) -
    ((B z (ex j) ^ 2 : ℝ) : ℂ) * U z)

end Magnetic
