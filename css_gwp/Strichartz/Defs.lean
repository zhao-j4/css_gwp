module

public import css_gwp.Gauge.Defs
public import css_gwp.Continuation.Defs

/-!
# Section 8: the linear paradifferential equation, definitions

* `paraOp A u = (i𝐃_t + 𝐃^j𝐃_j) u`: the operator of the linear paradifferential equation (Paralin).
  At heat-time `s` it is used with the connection `A.atS s`.
* `cSharp S X φ t s`: the control parameter `𝒞^♯(t, s)`.
* `scaledNorm a s n v = ‖(s^{1/2}𝐃)^{(n)} v‖_{L²}` and
  `scaledNormLe a s n v = ‖(s^{1/2}𝐃)^{(≤ n)} v‖_{L²}`.
* `paraEnergy n A s u t = ‖(s^{1/2}𝐃)^{(n)} u(t)‖²_{L²}`, as a real number.
* `mixedNorm I p q u = ‖u‖_{L^p_t L^q_x(I × ℝ²)}`.
* `IsAdmissible p q`: Strichartz admissible pairs in dimension two.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic

/-! ### The linear paradifferential equation -/

/-- The operator `(i𝐃_t + 𝐃^j𝐃_j) u` on time × space. -/
def paraOp (A : HConn) (u : HPlane → ℂ) (z : HPlane) : ℂ :=
  Complex.I * covD A es u z + covLap A ex u z

/-- The control parameter `𝒞^♯(t, s) = ‖Ḡ(t)‖_{L^∞} + ‖φ(t, s)‖²_{L^∞} + S⁻¹`. -/
def cSharp (S : ℝ) (X : ℝ → ℝ → FEConfig) (φ : DSpace → ℂ) (t s : ℝ) : ℝ≥0∞ :=
  eLpNorm (X t 0).G ⊤ volume + eLpNorm (dslice φ t s) ⊤ volume ^ 2 + ENNReal.ofReal S⁻¹

/-! ### Norms -/

/-- `‖(s^{1/2}𝐃)^{(n)} v‖_{L²}`, the sum over all words of length `n`. -/
def scaledNorm (a : Plane → Plane →L[ℝ] ℝ) (s : ℝ) (n : ℕ) (v : Plane → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ ((n : ℝ) / 2)) * planeNorm a n 2 v

/-- `‖(s^{1/2}𝐃)^{(≤ n)} v‖_{L²}`. -/
def scaledNormLe (a : Plane → Plane →L[ℝ] ℝ) (s : ℝ) (n : ℕ) (v : Plane → ℂ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (n + 1), scaledNorm a s m v

/-- `‖(s^{1/2}𝐃)^{(n)} u(t)‖²_{L²} = s^n ∑_{|J| = n} ‖𝐃_J u(t)‖²_{L²}`. -/
def paraEnergy (n : ℕ) (A : DConn) (s : ℝ) (u : HPlane → ℂ) (t : ℝ) : ℝ :=
  s ^ n * covSq n (A.slice t s) (sl u t)

/-- `‖u‖_{L^p_t L^q_x(I × ℝ²)}`. -/
def mixedNorm (I : Set ℝ) (p q : ℝ≥0∞) (u : HPlane → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun t => eLpNorm (sl u t) q volume) p (volume.restrict I)

/-- Strichartz admissible pairs: `2 ≤ p, q ≤ ∞`, `2/p + 2/q = 1` and `(p, q) ≠ (2, ∞)`. -/
structure IsAdmissible (p q : ℝ≥0∞) : Prop where
  two_le_left : 2 ≤ p
  two_le_right : 2 ≤ q
  scaling : 2 / p + 2 / q = 1
  not_endpoint : ¬(p = 2 ∧ q = ⊤)

end Magnetic
