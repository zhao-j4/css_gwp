module

public import css_gwp.Paradifferential.Defs
public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.Covariant.Iterated

/-!
# Section 6: estimates for the tension fields, definitions

At a time `t` and a heat-time `s`, a solution `(A, φ)` of (dP-CSS) is regarded as a configuration on
the plane. The norms below only contain derivatives in `x` of functions of `x`, so they have a
meaning for all `s ∈ [0, S]`, including the endpoints.

* `DConn.slice A t s`, `dslice f t s`: the slices `A_x(t, s)` and `f(t, s)`.
* `pathNorm a α n p u s = ‖s^α (s^{1/2} 𝐃)^{(n)} u(s)‖_{L^p}` and the difference `pathNormDiff`.
* `distPathE0`: the weak distance `dist_{𝓔⁰([0, S])}` (`def:weak-dist`) in terms of slices.
* `IsPathEnvelope`: an `𝔈`-frequency envelope (`def:freq-env`) in terms of slices.
* `DConn.mag`, `DConn.elec`, `ampSlice`, `schrSlice`: the fields `F₁₂`, `F_{tj}`, `Amp_j`, `CSS` on
  the slices.
* `highSource`, `lowSource`, `ampHigh`, `ampLow`: the decomposition of the Ampère tension field into
  a higher order and a lower order term, (6.7) and (6.8).
* `IsTensionSlice`: the equations at a fixed time `t`, in caloric gauge.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic

/-! ### Slices -/

/-- The magnetic potential `A_x(t, s)` on the plane. -/
def DConn.slice (A : DConn) (t s : ℝ) : Plane → Plane →L[ℝ] ℝ := sliceA (A.atS s) t

/-- The slice `f(t, s)` on the plane. -/
def dslice {F : Type*} (f : DSpace → F) (t s : ℝ) (x : Plane) : F := f (s, (t, x))

/-- The magnetic field `F₁₂(t, s)`. -/
def DConn.mag (A : DConn) (t s : ℝ) (x : Plane) : ℝ := curv (A.slice t s) (e 0) (e 1) x

/-- The electric field `F_{tj}(t, s)`. -/
def DConn.elec (A : DConn) (t s : ℝ) (j : Fin 2) (x : Plane) : ℝ := curv (A.atS s) es (ex j) (t, x)

/-- The Ampère tension field `Amp_j(t, s)`. -/
def ampSlice (A : DConn) (φ : DSpace → ℂ) (t s : ℝ) (j : Fin 2) (x : Plane) : ℝ :=
  ampTension (A.atS s) es ex (fun w => φ (s, w)) j (t, x)

/-- The Schrödinger tension field `CSS(t, s)`. -/
def schrSlice (lam : ℝ) (A : DConn) (φ : DSpace → ℂ) (t s : ℝ) (x : Plane) : ℂ :=
  schrTension lam (A.atS s) es ex (fun w => φ (s, w)) (t, x)

/-! ### Norms -/

/-- `‖𝐃^{(n)} u‖_{L^p}`, with classical derivatives, the sum over all words of length `n`. -/
def planeNorm (a : Plane → Plane →L[ℝ] ℝ) (n : ℕ) (p : ℝ≥0∞) (u : Plane → ℂ) : ℝ≥0∞ :=
  ∑ J : Fin n → Fin 2, eLpNorm (iterCovD a e (List.ofFn J) u) p volume

/-- `‖𝐃^{(n)} u - 𝐃'^{(n)} u'‖_{L^p}`, the sum over all words of length `n`. -/
def planeNormDiff (a a' : Plane → Plane →L[ℝ] ℝ) (n : ℕ) (p : ℝ≥0∞) (u u' : Plane → ℂ) : ℝ≥0∞ :=
  ∑ J : Fin n → Fin 2,
    eLpNorm (fun x => iterCovD a e (List.ofFn J) u x - iterCovD a' e (List.ofFn J) u' x) p volume

/-- `s ↦ ‖s^α (s^{1/2} 𝐃)^{(n)} u(s)‖_{L^p}`. -/
def pathNorm (a : ℝ → Plane → Plane →L[ℝ] ℝ) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) (u : ℝ → Plane → ℂ)
    (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (α + n / 2)) * planeNorm (a s) n p (u s)

/-- `s ↦ ‖s^α δ(s^{1/2} 𝐃)^{(n)} u(s)‖_{L^p}`. -/
def pathNormDiff (a a' : ℝ → Plane → Plane →L[ℝ] ℝ) (α : ℝ) (n : ℕ) (p : ℝ≥0∞)
    (u u' : ℝ → Plane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (α + n / 2)) * planeNormDiff (a s) (a' s) n p (u s) (u' s)

/-- The weak distance `dist_{𝓔⁰([0, S])}` between `(a, u)` and `(a', u')`, with data `X` and `X'`.
It has `N + 1` and `M` covariant derivatives in place of `2027` and `100`. This is `distE0`, written
in terms of slices. -/
def distPathE0 (N M : ℕ) (S : ℝ) (X X' : FEConfig) (a a' : ℝ → Plane → Plane →L[ℝ] ℝ)
    (u u' : ℝ → Plane → ℂ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (N + 2), scaleNorm (Ioo 0 S) 2 (pathNormDiff a a' 0 (m + 1) 2 u u') +
    eLpNorm (fun x => X.G x - X'.G x) 2 volume +
    ∑ m ∈ Finset.range (M + 1), planeNormDiff (a S) (a' S) (m + 1) 2 (u S) (u' S) +
    (∑ k, eLpNorm (fun x => a S x (e k) - a' S x (e k)) 4 volume +
      ∑ m ∈ Finset.range (M + 1), ∑ k, gradNorm (m + 1) 2 fun x => a S x (e k) - a' S x (e k)) +
    eLpNorm (fun x => u S x - u' S x) ⊤ volume

/-- `√𝚎¹[a, u]`, where
`𝚎¹[a, u](s) = ‖s^{-1/2}(s∇^{(2)}) e^{sΔ} Ḡ‖²_{L²} + ‖s^{-1/2}(s𝐃^{(2)}) u(s)‖²_{L²}`. -/
def pathProfile (X : FEConfig) (a : ℝ → Plane → Plane →L[ℝ] ℝ) (u : ℝ → Plane → ℂ) (s : ℝ) :
    ℝ≥0∞ :=
  ((ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * gradNorm 2 2 (heat s X.G)) ^ 2 +
    pathNorm a (-(1 / 2)) 2 2 u s ^ 2) ^ (1 / 2 : ℝ)

/-- `c` is an `𝔈`-frequency envelope for `(a, u)`, with data `X` and implicit constant `K`. This is
`IsFreqEnvelope`, written in terms of slices. -/
structure IsPathEnvelope (K : ℝ≥0) (lam S : ℝ) (X : FEConfig) (a : ℝ → Plane → Plane →L[ℝ] ℝ)
    (u : ℝ → Plane → ℂ) (c : ℝ → ℝ≥0∞) : Prop extends IsEnvelope S c (pathProfile X a u) where
  low_ge : X.higgsEnergy lam ^ (1 / 2 : ℝ) ≤ K * c S
  low_le : c S ≤ K * X.fullEnergy lam ^ (1 / 2 : ℝ)
  energy : ∫⁻ s in Ioo 0 S, c s ^ 2 * ENNReal.ofReal s⁻¹ ≤ K * X.fullEnergy lam

/-! ### The decomposition of the Ampère tension field -/

/-- The higher order part `-2 ε_{jk} Im(conj(𝐃^ℓφ) 𝐃_ℓ𝐃^kφ)` of the right side of the heat equation
for `Amp_j`. -/
def highSource (A : HConn) (φ : HPlane → ℂ) (j : Fin 2) (z : HPlane) : ℝ :=
  -2 * ∑ k, eps j k * ∑ l, (conj (covD A (ex l) φ z) * covD A (ex l) (covD A (ex k) φ) z).im

/-- The lower order part `-2 ε_{jk} F^{kℓ} Re(φ̄ 𝐃_ℓφ)` of the right side of the heat equation for
`Amp_j`. -/
def lowSource (A : HConn) (φ : HPlane → ℂ) (j : Fin 2) (z : HPlane) : ℝ :=
  -2 * ∑ k, eps j k * ∑ l, curv A (ex k) (ex l) z * (conj (φ z) * covD A (ex l) φ z).re

/-- The restriction of `A` to the time `t`, as a connection on heat-time × space. -/
def DConn.atT (A : DConn) (t : ℝ) : HConn := fun z =>
  (A (z.1, (t, z.2))).comp
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ Plane))

/-- The restriction of `f` to the time `t`, as a function on heat-time × space. -/
def atTime {F : Type*} (f : DSpace → F) (t : ℝ) (z : HPlane) : F := f (z.1, (t, z.2))

/-- The higher order term `HOT_j = (∂_s - Δ)⁻¹(𝐃φ · 𝐃^{(2)}φ)` of the Ampère tension field
(`eq:amp-heat-1`). It is real-valued. -/
def ampHigh (A : DConn) (φ : DSpace → ℂ) (t s : ℝ) (j : Fin 2) (x : Plane) : ℂ :=
  duhamel (fun z => (highSource (A.atT t) (atTime φ t) j z : ℂ)) (s, x)

/-- The lower order term `LOT_j = (∂_s - Δ)⁻¹(φ · F₁₂ · 𝐃φ)` of the Ampère tension field
(`eq:amp-heat-2`). It is real-valued. -/
def ampLow (A : DConn) (φ : DSpace → ℂ) (t s : ℝ) (j : Fin 2) (x : Plane) : ℂ :=
  duhamel (fun z => (lowSource (A.atT t) (atTime φ t) j z : ℂ)) (s, x)

/-! ### The equations at a fixed time -/

/-- The Ampère tension field `F_{tj} + ε_{jk} (Im(φ̄ 𝐃^kφ) + ∂^ℓF_ℓ^k)` for a given electric field
`E_j = F_{tj}`. -/
def ampField (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (j : Fin 2) (z : HPlane) : ℝ :=
  E j z + ∑ k, eps j k * (current A φ (ex k) z + ∑ l, fderiv ℝ (curv A (ex l) (ex k)) z (ex l))

/-- The right side of the covariant heat equation (5.4) for the Schrödinger tension field, for a
given electric field `E_j = F_{tj}`. -/
def schrSource (lam : ℝ) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (z : HPlane) : ℂ :=
  2 * ∑ l, (E l z : ℂ) * covD A (ex l) φ z -
    2 * Complex.I * ∑ j, (∑ l, (fderiv ℝ (curv A (ex l) (ex j)) z (ex l) : ℂ)) * covD A (ex j) φ z +
    (lam : ℂ) * ((∑ l, ‖covD A (ex l) φ z‖ ^ 2 : ℝ) * φ z +
      2 * ∑ l, ((conj (φ z) * covD A (ex l) φ z).re : ℂ) * covD A (ex l) φ z)

/-- The restriction of a smooth solution of (dP-CSS) to a fixed time, in caloric gauge: `(A, φ)` is
a caloric extension of `X`, `E_j` is the electric field `F_{tj}` and `Ψ` is the Schrödinger tension
field. -/
structure IsTensionSlice (lam S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ)
    (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ) : Prop where
  ext : IsSmoothExt lam S X A φ
  smooth_E : ∀ j, ContDiffOn ℝ ∞ (E j) (slab S)
  heat_E : ∀ j, ∀ z ∈ slab S, fderiv ℝ (E j) z es = lap ex (E j) z
  bound_E : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ j,
    eLpNorm (fun x : Plane => E j (s, x)) 2 volume ≤ M
  heat_amp : ∀ j, ∀ z ∈ slab S, fderiv ℝ (ampField A φ E j) z es - lap ex (ampField A φ E j) z =
    highSource A φ j z + lowSource A φ j z
  trace_amp : ∀ j, HasTrace 2 (ampField A φ E j) 0
  smooth_Ψ : ContDiffOn ℝ ∞ Ψ (slab S)
  eq_Ψ : ∀ z ∈ slab S, parOp A Ψ z = schrSource lam A φ E z
  bound_Ψ : ∃ M : ℝ, ∀ z ∈ slab S, ‖Ψ z‖ ≤ M
  trace_Ψ : HasTrace 2 Ψ 0

end Magnetic
