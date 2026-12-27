module

public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.Equations
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.Norms
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Evolution equations in caloric gauge

In caloric gauge `A_s = 0` the covariant derivative `𝐃_s` is the plain derivative `∂_s`. This
gives the pointwise ordinary differential equations in the heat-time for `φ`, `𝐃_j φ` and `A_k`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A function differentiable on the slab has the partial derivative `∂_s` in the heat-time. -/
theorem hasDerivAt_slice_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T s : ℝ} {U : HPlane → F} (hU : ContDiffOn ℝ ∞ U (slab T)) (hs : s ∈ Ioo 0 T) (x : Plane) :
    HasDerivAt (fun r : ℝ => U (r, x)) (fderiv ℝ U (s, x) es) s := by
  have hz : ((s, x) : HPlane) ∈ slab T := mem_slab.2 hs
  have h := ((hU.contDiffAt ((isOpen_slab T).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact (h.comp s (hasFDerivAt_prodMk_left (𝕜 := ℝ) s x)).hasDerivAt

/-- `∂_s φ = 𝐃^ℓ𝐃_ℓ φ` in caloric gauge. -/
theorem IsCaloricFlow.hasDerivAt_scalar {T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) {s : ℝ} (hs : s ∈ Ioo 0 T) (x : Plane) :
    HasDerivAt (fun r : ℝ => φ (r, x)) (covLap A ex φ (s, x)) s := by
  have hz : ((s, x) : HPlane) ∈ slab T := mem_slab.2 hs
  have he := h.eq _ hz
  rw [parOp, sub_eq_zero] at he
  have h0 : covD A es φ (s, x) = fderiv ℝ φ (s, x) es := by
    simp [covD, h.caloric _ hz]
  rw [← he, h0]
  exact hasDerivAt_slice_of_contDiffOn h.smooth hs x

/-- `∂_s 𝐃_j φ = 𝐃^ℓ𝐃_ℓ 𝐃_j φ - 2i F_j^ℓ 𝐃_ℓ φ` in caloric gauge. -/
theorem IsCaloricFlow.hasDerivAt_covD {T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) {s : ℝ} (hs : s ∈ Ioo 0 T) (x : Plane) (j : Fin 2) :
    HasDerivAt (fun r : ℝ => covD A (ex j) φ (r, x))
      (covLap A ex (covD A (ex j) φ) (s, x) -
        2 * Complex.I * ∑ l, (curv A (ex j) (ex l) (s, x) : ℂ) * covD A (ex l) φ (s, x)) s := by
  have hz : ((s, x) : HPlane) ∈ slab T := mem_slab.2 hs
  have he := parOp_covD h.ym h.smooth h.eq hz j
  rw [parOp, sub_eq_iff_eq_add] at he
  have h0 : covD A es (covD A (ex j) φ) (s, x) = fderiv ℝ (covD A (ex j) φ) (s, x) es := by
    simp [covD, h.caloric _ hz]
  have h1 := hasDerivAt_slice_of_contDiffOn
    (contDiffOn_covD (isOpen_slab T) h.ym.smooth h.smooth (ex j)) hs x
  rw [← h0, he] at h1
  convert h1 using 1
  ring

/-- `∂_s A_k = ∂^ℓ F_{ℓk}` in caloric gauge. -/
theorem IsCaloricFlow.hasDerivAt_conn {T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) {s : ℝ} (hs : s ∈ Ioo 0 T) (x : Plane) (k : Fin 2) :
    HasDerivAt (fun r : ℝ => A (r, x) (ex k))
      (∑ l, fderiv ℝ (curv A (ex l) (ex k)) (s, x) (ex l)) s := by
  have hz : ((s, x) : HPlane) ∈ slab T := mem_slab.2 hs
  have h1 := hasDerivAt_slice_of_contDiffOn
    (h.ym.smooth.clm_apply (contDiffOn_const (c := ex k))) hs x
  have h0 : (fun y => A y es) =ᶠ[𝓝 ((s, x) : HPlane)] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_slab T).mem_nhds hz] with y hy using h.caloric y hy
  have hc : curv A es (ex k) (s, x) = fderiv ℝ (fun y => A y (ex k)) (s, x) es := by
    rw [curv, h0.fderiv_eq]
    simp
  rw [← hc, h.ym.eq _ hz k] at h1
  exact h1

end Magnetic
