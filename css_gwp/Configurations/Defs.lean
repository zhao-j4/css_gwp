module

public import css_gwp.Conservation.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for Appendix B ("Spaces of configurations") of the paper

* `IsCutoff ρ`: the radial cutoff of the examples: `ρ = 1` on `[-1, 1]` and `ρ(r) = 0` for large `r`.
* `exConn ρ n α`, `exScalar ρ n α γ`: the configurations `(A^{(n,α,γ)}, φ^{(n,α,γ)})`, in Cartesian
  coordinates; `polar r θ` is the point with polar coordinates `(r, θ)`.
* `IsWeakJet N f V`: `V J = ∂_J f` for every word `J` of length at most `N`, in the sense of
  distributions. For covariant derivatives the corresponding notion is `IsCovJet`.
* `wordNorm V n p = ‖∇^{(n)} f‖_{L^p}`, `sobNorm V N = ‖f‖_{H^N}` and `zhidNorm V N = ‖f‖_{X^N}`, for
  a family `V` of weak derivatives of `f`. For a covariant jet these are the norms of `H^N_A`, `X^N_A`.
* `normSum p q f = ‖f‖_{L^p + L^q}`.
* `STerm`: the terms on the right side of the schematic formula for `𝐃_A^{(n)} - 𝐃_B^{(n)}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

/-! ### The examples -/

/-- `ρ` is a smooth function of the radius which is `1` for `|r| ≤ 1` and vanishes for large `r`. -/
structure IsCutoff (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  eq_one : ∀ r, |r| ≤ 1 → ρ r = 1
  eq_zero : ∃ R, ∀ r, R ≤ r → ρ r = 0

/-- The point `(r cos θ, r sin θ)`. -/
def polar (r θ : ℝ) : Plane := !₂[r * Real.cos θ, r * Real.sin θ]

/-- The magnetic potential `A^{(n,α,γ)} = (1 - ρ(r)) (n + α cos θ) dθ`, with
`dθ = (-x₂ dx₁ + x₁ dx₂) / r²` and `cos θ = x₁ / r`. -/
def exConn (ρ : ℝ → ℝ) (n : ℤ) (α : ℝ) (k : Fin 2) (x : Plane) : ℝ :=
  (1 - ρ ‖x‖) * (n + α * (x 0 / ‖x‖)) * ((if k = 0 then -x 1 else x 0) / ‖x‖ ^ 2)

/-- The scalar field `φ^{(n,α,γ)} = (1 - ρ(r)) e^{i log^γ(2 + r)} e^{i(nθ + α sin θ)}`, with
`e^{iθ} = (x₁ + i x₂) / r` and `sin θ = x₂ / r`. -/
def exScalar (ρ : ℝ → ℝ) (n : ℤ) (α γ : ℝ) (x : Plane) : ℂ :=
  ((1 - ρ ‖x‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.log (2 + ‖x‖) ^ γ : ℝ) : ℂ)) *
    (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)) ^ n *
      Complex.exp (Complex.I * ((α * (x 1 / ‖x‖) : ℝ) : ℂ))

/-! ### Weak derivatives and norms -/

section Jets

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `V J = ∂_J f` for every word `J` of length at most `N`, in the sense of distributions on `ℝ²`. -/
structure IsWeakJet (N : ℕ) (f : Plane → F) (V : List (Fin 2) → Plane → F) : Prop where
  nil : V [] = f
  cons : ∀ (j : Fin 2) (J : List (Fin 2)), J.length < N →
    HasWeakDeriv univ (e j) (V J) (V (j :: J))

omit [NormedSpace ℝ F] in
/-- `∑_{|J| = n} ‖V J‖_{L^p}`. -/
def wordNorm (V : List (Fin 2) → Plane → F) (n : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ J : Fin n → Fin 2, eLpNorm (V (List.ofFn J)) p volume

/-- `∑_{|J| ≤ N} ‖V J‖_{L²}`: the norm of `H^N`, or of `H^N_A` for a covariant jet. -/
def sobNorm (V : List (Fin 2) → Plane → F) (N : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (N + 1), wordNorm V n 2

/-- `‖V []‖_{L^∞} + ∑_{1 ≤ |J| ≤ N} ‖V J‖_{L²}`: the norm of `X^N`, or of `X^N_A` for a covariant
jet. -/
def zhidNorm (V : List (Fin 2) → Plane → F) (N : ℕ) : ℝ≥0∞ :=
  eLpNorm (V []) ⊤ volume + ∑ n ∈ Finset.Icc 1 N, wordNorm V n 2

/-- `‖f‖_{L^p + L^q}`. -/
def normSum (p q : ℝ≥0∞) (f : Plane → F) : ℝ≥0∞ :=
  ⨅ g : Plane → F, eLpNorm g p volume + eLpNorm (fun x => f x - g x) q volume

end Jets

/-- `‖A‖_{L⁴} + ‖∇A‖_{H^{N-1}}`, for a connection with weak derivatives `W k J = ∂_J A_k`. -/
def connNorm (W : Fin 2 → List (Fin 2) → Plane → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∑ k, (eLpNorm (W k []) 4 volume + ∑ n ∈ Finset.Icc 1 N, wordNorm (W k) n 2)

/-! ### Schematic terms -/

/-- A term `∂_{K₁} δ_{l₁} ⋯ ∂_{K_m} δ_{l_m} · 𝐃_L Φ`, given by the list of the pairs `(K_i, l_i)` and the
word `L`. -/
abbrev STerm := List (List (Fin 2) × Fin 2) × List (Fin 2)

namespace STerm

/-- The number of derivatives in a term. -/
def derivs (τ : STerm) : ℕ := (τ.1.map fun q => q.1.length).sum + τ.2.length

/-- The value `∂_{K₁} δ_{l₁} ⋯ ∂_{K_m} δ_{l_m} · 𝐃_L Φ`, for families `V k J = ∂_J δ_k` and
`U L = 𝐃_L Φ`. -/
def eval (V : Fin 2 → List (Fin 2) → Plane → ℝ) (U : List (Fin 2) → Plane → ℂ) (τ : STerm)
    (x : Plane) : ℂ :=
  (τ.1.map fun q => ((V q.2 q.1 x : ℝ) : ℂ)).prod * U τ.2 x

end STerm

end Magnetic
