module

public import css_gwp.Strichartz.Defs

/-!
# Section 9: covariant estimates for smooth solutions, definitions

* `covPath A φ s J`: the function `𝐃_J φ(s)` on time × space, with derivatives on the time slices.
  It has a meaning at all times `t ∈ [0, T]`.
* `hessMixed I p q α n A φ s = ‖s^α (s^{1/2}𝐃)^{(n)} (s𝐃^{(2)}) φ(s)‖_{L^p_t L^q_x(I × ℝ²)}`.
* `IsWeakEnvelope`: the properties of an `𝔈`-frequency envelope (`def:freq-env`) which the flow
  propagates: slowly varying, above the energy profile, and `√E_AH ≤ K c(S)`.
* `timeShift t₀ f`, `DConn.shift t₀ A`: translations in time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic

/-- `𝐃_J φ(s)` as a function on time × space. -/
def covPath (A : DConn) (φ : DSpace → ℂ) (s : ℝ) (J : List (Fin 2)) (z : HPlane) : ℂ :=
  iterCovD (A.slice z.1 s) e J (dslice φ z.1 s) z.2

/-- `‖s^α (s^{1/2}𝐃)^{(n)} (s𝐃^{(2)}) φ(s)‖_{L^p_t L^q_x(I × ℝ²)}`, the sum over all words. -/
def hessMixed (I : Set ℝ) (p q : ℝ≥0∞) (α : ℝ) (n : ℕ) (A : DConn) (φ : DSpace → ℂ) (s : ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (α + n / 2 + 1)) *
    ∑ J : Fin (n + 2) → Fin 2, mixedNorm I p q (covPath A φ s (List.ofFn J))

/-- The properties of a frequency envelope which are propagated by the flow: `c` is slowly varying,
lies above the energy profile, and `√E_AH ≤ K c(S)`. -/
structure IsWeakEnvelope (K : ℝ≥0) (lam S : ℝ) (X : FEConfig) (a : ℝ → Plane → Plane →L[ℝ] ℝ)
    (u : ℝ → Plane → ℂ) (c : ℝ → ℝ≥0∞) : Prop extends IsEnvelope S c (pathProfile X a u) where
  low_ge : X.higgsEnergy lam ^ (1 / 2 : ℝ) ≤ K * c S

/-- The translate `(s, (t, x)) ↦ f (s, (t₀ + t, x))`. -/
def timeShift {F : Type*} (t₀ : ℝ) (f : DSpace → F) (z : DSpace) : F :=
  f (z.1, (t₀ + z.2.1, z.2.2))

/-- The translate of a connection in time. -/
def DConn.shift (t₀ : ℝ) (A : DConn) : DConn := timeShift t₀ A

end Magnetic
