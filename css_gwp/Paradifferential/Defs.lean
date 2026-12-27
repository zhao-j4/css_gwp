module

public import css_gwp.Conservation.Defs
public import css_gwp.Caloric.MetricDefs

/-!
# Section 5: the paradifferential formulation of the Chern–Simons–Schrödinger equation

Definitions of Section 5 (`equation.tex`), on heat-time × time × space `ℝ × (ℝ × ℝ²)`.

* `SolvesDP A φ z`: the dynamic covariant heat equation (dP-φ), (dP-A) at the point `z`.
* `schrTension`, `ampTension`: the Schrödinger and Ampère tension fields.
* `BoundedHinfDP T S f`: `f ∈ C^∞_{t,s} H^∞_x`.
* `IsSmoothDP lam T S A φ X`: smooth solutions of (dP-CSS) on `[0, T] × ℝ² × [0, S]`
  (`def:smooth-dP`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic

/-! ### Heat-time × time × space -/

/-- `ℝ × (ℝ × ℝ²)` with coordinates `(s, (t, x))`: heat-time `s`, time `t` and space `x`. -/
abbrev DSpace := ℝ × HPlane

/-- The heat-time direction `∂_s`. -/
def ds : DSpace := (1, 0)

/-- The time direction `∂_t`. -/
def dt : DSpace := (0, es)

/-- The spatial directions `∂_1, ∂_2`. -/
def dx (j : Fin 2) : DSpace := (0, ex j)

/-- The directions `∂_t` (for `none`) and `∂_j` (for `some j`). -/
def dtx : Option (Fin 2) → DSpace
  | none => dt
  | some j => dx j

/-- The directions `∂_s` (for `none`), `∂_t` and `∂_j`. -/
def dstx : Option (Option (Fin 2)) → DSpace
  | none => ds
  | some μ => dtx μ

/-- Connection `1`-forms on heat-time × time × space. -/
abbrev DConn := DSpace → DSpace →L[ℝ] ℝ

/-- The open box `0 < s < S`, `0 < t < T`. -/
def dbox (T S : ℝ) : Set DSpace := Ioo 0 S ×ˢ slab T

/-- The closed box `[0, T] × ℝ² × [0, S]`. -/
def dboxClosed (T S : ℝ) : Set DSpace := Icc 0 S ×ˢ (Icc 0 T ×ˢ univ)

/-- The connection `(A_t, A_x)(s)` on time × space at heat-time `s`. -/
def DConn.atS (A : DConn) (s : ℝ) : HConn := fun z =>
  (A (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ HPlane)

/-! ### The tension fields -/

section Tension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Schrödinger tension field `(i𝐃_t + 𝐃^j𝐃_j + (lam/2)(1 - |φ|²)) φ`, with `𝐃_t = 𝐃_v`,
`𝐃_j = 𝐃_{d j}`. -/
def schrTension (lam : ℝ) (A : E → E →L[ℝ] ℝ) (v : E) (d : Fin 2 → E) (φ : E → ℂ) (z : E) : ℂ :=
  Complex.I * covD A v φ z + covLap A d φ z + ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * φ z

/-- The Ampère tension field `F_{tj} + ε_{jk} (Im(φ̄ 𝐃^kφ) + ∂^ℓF_ℓ^k)`. -/
def ampTension (A : E → E →L[ℝ] ℝ) (v : E) (d : Fin 2 → E) (φ : E → ℂ) (j : Fin 2) (z : E) : ℝ :=
  curv A v (d j) z +
    ∑ k, eps j k * (current A φ (d k) z + ∑ l, fderiv ℝ (curv A (d l) (d k)) z (d l))

end Tension

/-! ### The paradifferential formulation -/

/-- The dynamic covariant heat equation at the point `z`: `(𝐃_s - 𝐃^ℓ𝐃_ℓ) φ = 0` (dP-φ) and
`F_{sμ} = ∂^ℓF_{ℓμ}` for `μ = t, 1, 2` (dP-A). -/
structure SolvesDP (A : DConn) (φ : DSpace → ℂ) (z : DSpace) : Prop where
  scalar : covD A ds φ z - covLap A dx φ z = 0
  gauge : ∀ μ, curv A ds (dtx μ) z = ∑ l, fderiv ℝ (curv A (dx l) (dtx μ)) z (dx l)

/-- `f ∈ C^∞_{t,s} H^∞_x` on `(0, T) × ℝ² × (0, S)`: every derivative in `s`, `t` and `x` is bounded
in `L²_x`, uniformly in `(t, s)`. -/
def BoundedHinfDP {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T S : ℝ) (f : DSpace → F) :
    Prop :=
  ∀ J : List (Option (Option (Fin 2))), ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ t ∈ Ioo 0 T,
    eLpNorm (fun x : Plane => iterD dstx J f (s, (t, x))) 2 volume ≤ M

/-- **Definition 5.1** (`def:smooth-dP`). `(A, φ)` is a smooth solution of (dP-CSS) on
`[0, T] × ℝ² × [0, S]`, with slices `X t s = (A_x(t, s), φ(t, s))`. The equations at `s = 0` are
those of the restriction of `(A, φ)` to `s = 0`. The constant `ε` in the definition of `𝔈(S)` is
`1/2`, as in `IsSmoothExt`. -/
structure IsSmoothDP (lam T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) : Prop where
  smooth_A : ContDiffOn ℝ ∞ A (dboxClosed T S)
  smooth_φ : ContDiffOn ℝ ∞ φ (dboxClosed T S)
  heat : ∀ z ∈ dbox T S, SolvesDP A φ z
  css : ∀ z ∈ slab T, SolvesCSS lam (A.atS 0) (fun w => φ (0, w)) z
  slice_a : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, ∀ k, (X t s).a k = fun x => A (s, (t, x)) (dx k)
  slice_φ : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, (X t s).φ = fun x => φ (s, (t, x))
  smooth_slice : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, IsSmoothConfig (X t s)
  energy : ∀ N, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S,
    covEnergy N (sliceA (A.atS s) t) (fun x => φ (s, (t, x))) ≤ M
  mem : ∀ t ∈ Icc 0 T, MemE (1 / 2) lam S (X t 0)
  continuous : ∀ t ∈ Icc 0 T, Tendsto (fun r => distE (X r 0) (X t 0)) (𝓝[Icc 0 T] t) (𝓝 0)
  potential_t : BoundedHinfDP T S fun z => A z dt
  potential_s : BoundedHinfDP T S fun z => A z ds
  potential_x : ∀ j k, BoundedHinfDP T S fun z => fderiv ℝ (fun w => A w (dx k)) z (dx j)

end Magnetic
