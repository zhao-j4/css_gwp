module

public import css_gwp.Energy.Defs
public import css_gwp.Gauge.Defs
public import css_gwp.Introduction.Topology

/-!
# Definitions for Section 10

* `covDiff A A' φ φ' s J = 𝐃_J φ(s) - 𝐃'_J φ'(s)`.
* `wordSource`: the right side of the Schrödinger equation for `𝐃_J φ(s)`.
* `highDiff`, `lowDiff`: the squares of the first and third part of the weak distance.
* `sqDistE0`: the square of the weak distance `dist_{𝓔⁰([0, S])}(t)`, as in the paper.
* `cutSq`: the localised `L²` distance `∫ η² (|φ - φ'|² + |A - A'|²)` of two configurations.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

/-! ### Differences of covariant derivatives -/

/-- `δ𝐃_J φ(s) = 𝐃_J φ(s) - 𝐃'_J φ'(s)`, a function on `[0, T] × ℝ²`. -/
def covDiff (A A' : DConn) (φ φ' : DSpace → ℂ) (s : ℝ) (J : List (Fin 2)) (z : HPlane) : ℂ :=
  covPath A φ s J z - covPath A' φ' s J z

/-- The right side of the Schrödinger equation for `𝐃_J φ(s)`, for a word `J` of length `n + 1`:
`∑_{|K|+|L|=n} c_{KLj} ∂_K F_{tj} 𝐃_L φ + ∑_{|K|+|L|=n+1} d_{KL} ∂_K F₁₂ 𝐃_L φ + 𝐃_J CSS
- (lam/2) 𝐃_J ((1 - |φ|²) φ)`. -/
def wordSource (lam : ℝ) (n : ℕ) (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ)
    (d : List (Fin 2) → List (Fin 2) → ℂ) (J : List (Fin 2)) (A : DConn) (φ : DSpace → ℂ) (s : ℝ)
    (z : HPlane) : ℂ :=
  (∑ m ∈ Finset.antidiagonal n, ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2, ∑ j,
      c (List.ofFn K) (List.ofFn L) j *
        iterD ex (List.ofFn K) (fun w => (curv (A.atS s) es (ex j) w : ℂ)) z *
          covPath A φ s (List.ofFn L) z) +
    (∑ m ∈ Finset.antidiagonal (n + 1), ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2,
      d (List.ofFn K) (List.ofFn L) *
        iterD ex (List.ofFn K) (fun w => (curv (A.atS s) (ex 0) (ex 1) w : ℂ)) z *
          covPath A φ s (List.ofFn L) z) +
    iterCovD (A.atS s) ex J (schrTension lam (A.atS s) es ex fun w => φ (s, w)) z -
    (lam / 2 : ℂ) *
      iterCovD (A.atS s) ex J (fun w => ((1 - ‖φ (s, w)‖ ^ 2 : ℝ) : ℂ) * φ (s, w)) z

/-! ### The weak distance -/

/-- `‖δ(s^{1/2}𝐃)^{(≤ N+1)} (s^{1/2}𝐃) φ(t)‖²_{L²_{ds/s} L²_x}`, the sum over all words. -/
def highDiff (N : ℕ) (S : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (N + 2), ∑ J : Fin (m + 1) → Fin 2, ∫⁻ s in Ioo 0 S,
    ENNReal.ofReal (s ^ ((m : ℝ) + 1)) *
      eLpNorm (sl (covDiff A A' φ φ' s (List.ofFn J)) t) 2 volume ^ 2 * ENNReal.ofReal s⁻¹

/-- `‖δ𝐃^{(≤ M)} 𝐃φ(t, S)‖²_{L²_x}`, the sum over all words. -/
def lowDiff (M : ℕ) (S : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (M + 1), ∑ J : Fin (m + 1) → Fin 2,
    eLpNorm (sl (covDiff A A' φ φ' S (List.ofFn J)) t) 2 volume ^ 2

/-- `|dist_{𝓔⁰([0, S])}(t)|²`, the sum of the squares of the norms. `distPathE0` is the sum of the
norms, which is equivalent. The paper has `N = 2026` and `M = 100`. -/
def sqDistE0 (N M : ℕ) (S : ℝ) (X X' : ℝ → ℝ → FEConfig) (A A' : DConn) (φ φ' : DSpace → ℂ)
    (t : ℝ) : ℝ≥0∞ :=
  highDiff N S A A' φ φ' t + eLpNorm (fun x => (X t 0).G x - (X' t 0).G x) 2 volume ^ 2 +
    lowDiff M S A A' φ φ' t +
    ∑ k, eLpNorm (fun x => A.pot t S k x - A'.pot t S k x) 4 volume ^ 2 +
    ∑ m ∈ Finset.range (M + 1), ∑ k, ∑ J : Fin (m + 1) → Fin 2,
      eLpNorm (iterD e (List.ofFn J) fun x => A.pot t S k x - A'.pot t S k x) 2 volume ^ 2 +
    eLpNorm (fun x => dslice φ t S x - dslice φ' t S x) ⊤ volume ^ 2

/-! ### Finite-energy solutions -/

/-- `∫ η² (|φ - φ'|² + ∑_k |A_k - A'_k|²) dx`. -/
def cutSq (η : Plane → ℝ) (X X' : FEConfig) : ℝ :=
  ∫ x, η x ^ 2 * (‖X.φ x - X'.φ x‖ ^ 2 + ∑ k, (X.a k x - X'.a k x) ^ 2)

end Magnetic
