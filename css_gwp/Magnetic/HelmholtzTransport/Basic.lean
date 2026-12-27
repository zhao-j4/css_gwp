module

public import css_gwp.Magnetic.Helmholtz
public import css_gwp.Magnetic.YangMillsHeatFlow
public import css_gwp.Magnetic.Covariant.Iterated
public import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
public import css_gwp.Magnetic.Parabolic.Norms

/-!
# Slices of functions on the slab

Restriction of smooth functions on `(0, S) × ℝ²` to a fixed heat time, and integration by parts on
the plane. Helpers for `css_gwp.Magnetic.HelmholtzTransport`.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Pointwise

namespace Magnetic.HelmholtzTransport

/-! ### Slices -/

lemma mem_slab_mk {S s : ℝ} (hs : s ∈ Ioo 0 S) (y : Plane) : ((s, y) : HPlane) ∈ slab S :=
  ⟨hs, mem_univ _⟩

lemma slice_hasFDerivAt {f : HPlane → ℝ} {s : ℝ} {y : Plane}
    (hf : DifferentiableAt ℝ f (s, y)) :
    HasFDerivAt (fun y => f (s, y))
      ((fderiv ℝ f (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) y :=
  hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)

lemma slice_fderiv {f : HPlane → ℝ} {s : ℝ} {y : Plane}
    (hf : DifferentiableAt ℝ f (s, y)) (j : Fin 2) :
    fderiv ℝ (fun y => f (s, y)) y (e j) = fderiv ℝ f (s, y) (ex j) := by
  rw [(slice_hasFDerivAt hf).fderiv]
  rfl

lemma contDiff_slice_of_slab {S s : ℝ} (hs : s ∈ Ioo 0 S) {f : HPlane → ℝ}
    (hf : ContDiffOn ℝ ∞ f (slab S)) : ContDiff ℝ ∞ (fun y => f (s, y)) :=
  contDiffOn_univ.1 (hf.comp (contDiff_prodMk_right s).contDiffOn fun y _ => mem_slab_mk hs y)

/-- Integration by parts on the plane for a test function against a smooth function. -/
lemma integral_fderiv_mul_eq {η a : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (ha : ContDiff ℝ ∞ a) (v : Plane) :
    ∫ x, fderiv ℝ η x v * a x = -∫ x, η x * fderiv ℝ a x v := by
  have h := hasWeakDeriv_of_contDiffOn isOpen_univ
    (ha.of_le (by simp)).contDiffOn v
  simpa only [smul_eq_mul] using h.2.2 η hη hc (subset_univ _)

lemma contDiffOn_comp_A {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A)
    (v : HPlane) : ContDiffOn ℝ ∞ (fun z => A z v) (slab S) :=
  hA.smooth.clm_apply contDiffOn_const

end Magnetic.HelmholtzTransport
