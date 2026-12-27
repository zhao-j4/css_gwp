module

public import css_gwp.Caloric.Defs

/-!
# Metrics and frequency envelopes: definitions

The metric `distE` on finite-energy configurations (`def:topology-1`) is in `css_gwp.Basic`.

* `IsSmoothExt lam S X A φ`: `(A, φ)` is the `𝔈`-caloric extension to `[0, S] × ℝ²` of the
  configuration `X ∈ 𝔈(S)`, in the smooth representative of `IsCaloricFlow`.
* `distE1`, `distE0`: the metric on caloric extensions (`def:dist-2`) and the weak distance
  (`def:weak-dist`). The numbers of derivatives are parameters; the paper takes
  `N = 2026` and `M = 100`.
* `energyProfile`, `IsFreqEnvelope`, `freqEnv`: the energy profile `𝚎¹[A, φ]`, frequency envelopes,
  and the envelope constructed in `prop:env-stable`.
* `IsSlice A φ s Y`: the configuration `Y` is the time slice `(A(s), φ(s))`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

/-- Connection `1`-forms on heat-time × space. -/
abbrev HConn := HPlane → HPlane →L[ℝ] ℝ

/-- `(A, φ)` is the smooth representative of the `𝔈`-caloric extension of `X ∈ 𝔈(S)` to
`[0, S] × ℝ²`. The flow exists on a slightly longer interval, so that the values at `s = S`
are those of a smooth function. The constant `ε` in the definition of `𝔈(S)` is `1/2`. -/
structure IsSmoothExt (lam S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) : Prop where
  mem : MemE (1 / 2) lam S X
  flow : ∃ T, S < T ∧ IsCaloricFlow T X A φ

/-- `‖δ 𝐃^{(n)} U(s)‖_{L^p_x}`, the sum over all words of length `n`. -/
def jetDiff (A A' : HConn) (n : ℕ) (p : ℝ≥0∞) (U U' : HPlane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ∑ J : Fin n → Fin 2, eLpNorm (fun x : Plane =>
    iterCovD A ex (List.ofFn J) U (s, x) - iterCovD A' ex (List.ofFn J) U' (s, x)) p volume

/-! ### Metrics -/

/-- The metric `dist_{𝓔¹([0, S])}` on caloric extensions, with `N` and `M` covariant derivatives
in place of `2026` and `100`. -/
def distE1 (N M : ℕ) (S : ℝ) (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (N + 1),
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') +
    distG X X' + ∑ m ∈ Finset.range (M + 1), jetDiff A A' (m + 1) 2 φ φ' S + distA X X' +
    eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume

/-- `‖δA(S)‖_{L⁴} + ‖∇δA(S)‖_{H^M}`. -/
def distAS (M : ℕ) (S : ℝ) (A A' : HConn) : ℝ≥0∞ :=
  ∑ k, eLpNorm (fun x : Plane => A (S, x) (ex k) - A' (S, x) (ex k)) 4 volume +
    ∑ m ∈ Finset.range (M + 1), ∑ k, ∑ J : Fin (m + 1) → Fin 2, eLpNorm (fun x : Plane =>
      iterD ex (List.ofFn J) (fun z => A z (ex k) - A' z (ex k)) (S, x)) 2 volume

/-- The weak distance `dist_{𝓔⁰([0, S])}`, with `N + 1` and `M` covariant derivatives in place of
`2027` and `100`, and with the sum of the norms in place of the square root of the sum of their
squares. -/
def distE0 (N M : ℕ) (S : ℝ) (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (N + 2), scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (m + 1) 2 φ φ') +
    eLpNorm (fun x => X.G x - X'.G x) 2 volume +
    ∑ m ∈ Finset.range (M + 1), jetDiff A A' (m + 1) 2 φ φ' S + distAS M S A A' +
    eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume

/-! ### Frequency envelopes -/

/-- The energy profile
`𝚎¹[A, φ](s) = ‖s^{-1/2}(s∇^{(2)}) e^{sΔ} Ḡ‖²_{L²} + ‖s^{-1/2}(s𝐃^{(2)}) φ(s)‖²_{L²}`. -/
def energyProfile (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * gradNorm 2 2 (heat s X.G)) ^ 2 +
    parNorm A (-(1 / 2)) 2 2 φ s ^ 2

/-- `√𝚎¹[A, φ]`. -/
def rootProfile (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  energyProfile X A φ s ^ (1 / 2 : ℝ)

/-- `E_AH[A, φ] + ‖∇G‖²_{L²}`. -/
def FEConfig.fullEnergy (lam : ℝ) (X : FEConfig) : ℝ≥0∞ :=
  X.higgsEnergy lam + ∑ j, eLpNorm (X.dG j) 2 volume ^ 2

/-- `c` is an `𝔈`-frequency envelope for `(A, φ)`, with implicit constant `K`. The upper bounds
contain `‖∇Ḡ‖²` in addition to the abelian Higgs energy. -/
structure IsFreqEnvelope (K : NNReal) (lam S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ)
    (c : ℝ → ℝ≥0∞) : Prop extends IsEnvelope S c (rootProfile X A φ) where
  low_ge : X.higgsEnergy lam ^ (1 / 2 : ℝ) ≤ K * c S
  low_le : c S ≤ K * X.fullEnergy lam ^ (1 / 2 : ℝ)
  energy : ∫⁻ s in Ioo 0 S, c s ^ 2 * ENNReal.ofReal s⁻¹ ≤ K * X.fullEnergy lam

/-- The frequency envelope constructed in the paper. -/
def freqEnv (lam S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  maxEnv S (rootProfile X A φ) s +
    ENNReal.ofReal ((s / S) ^ (1 / 1000 : ℝ)) * X.higgsEnergy lam ^ (1 / 2 : ℝ)

/-! ### Time slices -/

/-- The finite-energy configuration `Y` is the time slice `(A(s), φ(s))`, with its classical
derivatives. -/
structure IsSlice (A : HConn) (φ : HPlane → ℂ) (s : ℝ) (Y : FEConfig) : Prop where
  a : ∀ k, Y.a k = fun x => A (s, x) (ex k)
  scalar : Y.φ = fun x => φ (s, x)
  da : ∀ j k, Y.da j k = fun x => fderiv ℝ (fun z => A z (ex k)) (s, x) (ex j)
  Dφ : ∀ j, Y.Dφ j = fun x => covD A (ex j) φ (s, x)
  dG : ∀ j, Y.dG j = fun x => fderiv ℝ (gaussField A φ) (s, x) (ex j)

end Magnetic
