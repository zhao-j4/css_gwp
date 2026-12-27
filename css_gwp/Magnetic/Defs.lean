module

public import css_gwp.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Definitions for Section 2 ("Preliminaries") of the paper

The weak derivatives `HasWeakDeriv`, `HasWeakCovD` and the plane `Plane` are in `css_gwp.Basic`.

Conventions.

* The paper's indices `1, 2` are Lean's `0, 1 : Fin 2`.
* A connection `1`-form on a real normed space `E` is a map `A : E → E →L[ℝ] ℝ`; its component
  `A_v` in the direction `v : E` is `fun x => A x v`. The same definitions are used on
  `E = ℝ²` (`Plane`) and on heat-time × space `E = ℝ × ℝ²` (`HPlane`, coordinates `(s, x)`).
* All norms are valued in `ℝ≥0∞`, so an inequality with finite right side *proves* that the left
  side is finite.
* `𝐃^{(n)}` denotes all words `𝐃_{j₁} ⋯ 𝐃_{jₙ}`, and the norm of `𝐃^{(n)} Φ` is the sum of the
  norms over all words, exactly as in the paper's notation section.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic

/-! ### Covariant calculus (classical derivatives) -/

section Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Covariant derivative `𝐃_v Φ = ∂_v Φ - i A_v Φ` in the direction `v`. -/
def covD (A : E → E →L[ℝ] ℝ) (v : E) (Φ : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ Φ x v - Complex.I * (A x v : ℂ) * Φ x

/-- Curvature `F_{vw} = ∂_v A_w - ∂_w A_v`. -/
def curv (A : E → E →L[ℝ] ℝ) (v w : E) (x : E) : ℝ :=
  fderiv ℝ (fun y => A y w) x v - fderiv ℝ (fun y => A y v) x w

/-- Covariant Laplacian `𝐃^j 𝐃_j Φ` along the directions `d j`. -/
def covLap {ι : Type*} [Fintype ι] (A : E → E →L[ℝ] ℝ) (d : ι → E) (Φ : E → ℂ) (x : E) : ℂ :=
  ∑ j, covD A (d j) (covD A (d j) Φ) x

/-- Laplacian `∂^j ∂_j f` along the directions `d j`. -/
def lap {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ι → E) (f : E → F) (x : E) : F :=
  ∑ j, fderiv ℝ (fun y => fderiv ℝ f y (d j)) x (d j)

/-- Iterated covariant derivative `𝐃_{j₁} ⋯ 𝐃_{jₙ} Φ` for the word `[j₁, …, jₙ]`. -/
def iterCovD {ι : Type*} (A : E → E →L[ℝ] ℝ) (d : ι → E) : List ι → (E → ℂ) → E → ℂ
  | [], Φ => Φ
  | j :: J, Φ => covD A (d j) (iterCovD A d J Φ)

/-- Iterated partial derivative `∂_{j₁} ⋯ ∂_{jₙ} f` for the word `[j₁, …, jₙ]`. -/
def iterD {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (d : ι → E) :
    List ι → (E → F) → E → F
  | [], f => f
  | j :: J, f => fun x => fderiv ℝ (iterD d J f) x (d j)

/-- Gauge transform `A + dχ` of a connection. -/
def gaugeA (χ : E → ℝ) (A : E → E →L[ℝ] ℝ) (x : E) : E →L[ℝ] ℝ := A x + fderiv ℝ χ x

/-- Gauge transform `e^{iχ} Φ` of a scalar field. -/
def gaugeΦ (χ : E → ℝ) (Φ : E → ℂ) (x : E) : ℂ := Complex.exp (Complex.I * (χ x : ℂ)) * Φ x

end Classical

/-! ### Weak derivatives -/

section Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  {F : Type*} [NormedAddCommGroup F]

/-- `f ∈ L^p_loc`: `f ∈ L^p(K)` for every compact `K`. -/
def MemLpLoc (f : E → F) (p : ℝ≥0∞) : Prop :=
  ∀ K : Set E, IsCompact K → MemLp f p (volume.restrict K)

end Weak

/-! ### The plane and magnetic Sobolev spaces -/

/-- `U J = 𝐃_J Φ` for every word `J` of length at most `N`, in the sense of distributions on `ℝ²`.
The family `U` is determined by `Φ` up to null sets. -/
structure IsCovJet (A : Plane → Plane →L[ℝ] ℝ) (N : ℕ) (Φ : Plane → ℂ)
    (U : List (Fin 2) → Plane → ℂ) : Prop where
  nil : U [] = Φ
  cons : ∀ (j : Fin 2) (J : List (Fin 2)), J.length < N →
    HasWeakCovD univ A (e j) (U J) (U (j :: J))

/-- `‖𝐃^{(n)} Φ‖_{L^p}`, the sum over all words of length `n` of `‖𝐃_J Φ‖_{L^p}`. -/
def jetNorm (U : List (Fin 2) → Plane → ℂ) (n : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ J : Fin n → Fin 2, eLpNorm (U (List.ofFn J)) p volume

/-- `Φ` belongs to the magnetic Sobolev space `H^N_A(ℝ²)`, with weak derivatives `U J = 𝐃_J Φ`. -/
def MemHA (A : Plane → Plane →L[ℝ] ℝ) (N : ℕ) (Φ : Plane → ℂ)
    (U : List (Fin 2) → Plane → ℂ) : Prop :=
  IsCovJet A N Φ U ∧ ∀ n ≤ N, jetNorm U n 2 < ⊤

/-- `Φ` belongs to the magnetic Zhidkov space `X^N_A(ℝ²)`, with weak derivatives `U J = 𝐃_J Φ`. -/
def MemXA (A : Plane → Plane →L[ℝ] ℝ) (N : ℕ) (Φ : Plane → ℂ)
    (U : List (Fin 2) → Plane → ℂ) : Prop :=
  IsCovJet A N Φ U ∧ eLpNorm Φ ⊤ volume < ⊤ ∧ ∀ n, 1 ≤ n → n ≤ N → jetNorm U n 2 < ⊤

/-- Helmholtz decomposition `A = B + C` in `L^p(ℝ²)`: `B = ℙ^df A` is divergence free and
`C = ℙ^cf A` is curl free, in the sense of distributions. -/
structure IsHelmholtz (p : ℝ≥0∞) (A B C : Fin 2 → Plane → ℝ) : Prop where
  memLp_df : ∀ j, MemLp (B j) p volume
  memLp_cf : ∀ j, MemLp (C j) p volume
  add : ∀ j, A j =ᵐ[volume] fun x => B j x + C j x
  div_free : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ x, (fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x) = 0
  curl_free : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ x, (fderiv ℝ ψ x (e 0) * C 1 x - fderiv ℝ ψ x (e 1) * C 0 x) = 0

/-! ### The linear heat propagator -/

/-- The heat kernel `G_s(x) = (4πs)⁻¹ e^{-|x|²/4s}` on `ℝ²`. -/
def heatKernel (s : ℝ) (x : Plane) : ℝ :=
  (4 * Real.pi * s)⁻¹ * Real.exp (-(‖x‖ ^ 2) / (4 * s))

/-- The linear heat propagator `e^{sΔ} f = G_s * f`. -/
def heat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : ℝ) (f : Plane → F)
    (x : Plane) : F :=
  ∫ y, heatKernel s (x - y) • f y

/-- The linear heat propagator on nonnegative functions, valued in `[0, ∞]`. -/
def heatL (s : ℝ) (g : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (heatKernel s (x - y)) * g y

/-- `‖∇^{(n)} f‖_{L^p}`, the sum over all words of length `n` of `‖∂_J f‖_{L^p}`. -/
def gradNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (p : ℝ≥0∞)
    (f : Plane → F) : ℝ≥0∞ :=
  ∑ J : Fin n → Fin 2, eLpNorm (iterD e (List.ofFn J) f) p volume

/-! ### Heat-time × space -/

/-- Heat-time × space `ℝ × ℝ²`, with coordinates `(s, x)`. -/
abbrev HPlane := ℝ × Plane

/-- The heat-time direction `∂_s`. -/
def es : HPlane := (1, 0)

/-- The spatial directions `∂_1, ∂_2` in heat-time × space. -/
def ex (j : Fin 2) : HPlane := (0, e j)

/-- The open slab `(0, S) × ℝ²`. -/
def slab (S : ℝ) : Set HPlane := Ioo 0 S ×ˢ univ

/-- `(𝐃_s - 𝐃^ℓ 𝐃_ℓ) U`. -/
def parOp (A : HPlane → HPlane →L[ℝ] ℝ) (U : HPlane → ℂ) (z : HPlane) : ℂ :=
  covD A es U z - covLap A ex U z

/-- The magnetic field `F₁₂` of a connection on heat-time × space. -/
def magField (A : HPlane → HPlane →L[ℝ] ℝ) (z : HPlane) : ℝ := curv A (ex 0) (ex 1) z

/-- The scale-invariant measure `ds/s` on `I ⊆ (0, ∞)`. -/
def heatMeasure (I : Set ℝ) : Measure ℝ :=
  (volume.restrict I).withDensity fun s => ENNReal.ofReal s⁻¹

/-- `‖g‖_{L^q_{ds/s}(I)}`. -/
def scaleNorm (I : Set ℝ) (q : ℝ≥0∞) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ := eLpNorm g q (heatMeasure I)

/-- `‖g‖_{L^∞_s(I)}`, as a genuine supremum. -/
def supNorm (I : Set ℝ) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ := ⨆ s ∈ I, g s

/-- `s ↦ ‖s^α (s^{1/2} 𝐃)^{(n)} U(s)‖_{L^p_x}`; the choice `A = 0` gives
`‖s^α (s^{1/2} ∇)^{(n)} U(s)‖_{L^p_x}`. -/
def parNorm (A : HPlane → HPlane →L[ℝ] ℝ) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) (U : HPlane → ℂ) (s : ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (α + n / 2)) *
    ∑ J : Fin n → Fin 2, eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) U (s, x)) p volume

/-- `s ↦ ‖s^α δ(s^{1/2} 𝐃)^{(n)} U(s)‖_{L^p_x}`, where
`δ 𝐃_J U = 𝐃_J U - 𝐃'_J U'` and `𝐃' = ∇ - iA'`. -/
def parNormDiff (A A' : HPlane → HPlane →L[ℝ] ℝ) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) (U U' : HPlane → ℂ)
    (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (α + n / 2)) *
    ∑ J : Fin n → Fin 2, eLpNorm (fun x : Plane =>
      iterCovD A ex (List.ofFn J) U (s, x) - iterCovD A' ex (List.ofFn J) U' (s, x)) p volume

/-- `U(s) → U₀` in `L^p_loc(ℝ²)` as `s → 0⁺`: the sense in which heat-temporal initial data are
attained. -/
def HasTrace {F : Type*} [NormedAddCommGroup F] (p : ℝ≥0∞) (U : HPlane → F) (U₀ : Plane → F) :
    Prop :=
  ∀ K : Set Plane, IsCompact K →
    Tendsto (fun s : ℝ => eLpNorm (fun x => U (s, x) - U₀ x) p (volume.restrict K))
      (𝓝[>] 0) (𝓝 0)

/-- `U` has at most exponential growth on `(0, S) × ℝ²`, in the integrated sense
`∫₀^S ∫ e^{-c|x|} |U| dx ds < ∞` for some `c`. This holds for instance if
`U ∈ L^∞_s (L^p + L^q)_x`, `1 ≤ p, q ≤ ∞`. -/
def ExpGrowth (S : ℝ) (U : HPlane → ℂ) : Prop :=
  ∃ c : ℝ, ∫⁻ z in slab S, ENNReal.ofReal (Real.exp (-c * ‖z.2‖)) * ‖U z‖ₑ < ⊤

/-- `A` is a smooth solution on `(0, S) × ℝ²` of the abelian Yang–Mills heat flow
`F_{sj} = ∂^ℓ F_{ℓj}`. No gauge condition is imposed. -/
structure IsYMHeatFlow (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ A (slab S)
  eq : ∀ z ∈ slab S, ∀ j, curv A es (ex j) z = ∑ l, fderiv ℝ (curv A (ex l) (ex j)) z (ex l)

/-- Caloric gauge `A_s = 0` on `(0, S) × ℝ²`. -/
def IsCaloric (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ) : Prop := ∀ z ∈ slab S, A z es = 0

/-- The magnetic field of `A` is square integrable on `(0, S) × ℝ²` and attains the initial data
`F₀` in `L²_loc`. -/
structure HasMagneticData (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ) (F₀ : Plane → ℝ) : Prop where
  memLp : MemLp (magField A) 2 (volume.restrict (slab S))
  trace : HasTrace 2 (magField A) F₀

end Magnetic
