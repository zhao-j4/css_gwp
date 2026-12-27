module

public import css_gwp.Tension.Slice.Fields
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Restrictions at interior times

For `0 < t < T`, derivatives in `(s, x)` of the restriction of a function which is smooth on the
open box are restrictions of its derivatives. The same holds for the slices at a heat-time `s`,
which give functions of `(t, x)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {T S t : ℝ} {A : DConn} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : DSpace → F} {φ : DSpace → ℂ} {z : HPlane}

/-- `atPt t` maps the slab into the open box. -/
theorem atPt_mem_dbox (ht : t ∈ Ioo 0 T) (hz : z ∈ slab S) : atPt t z ∈ dbox T S :=
  ⟨hz.1, ht, mem_univ _⟩

/-- Restrictions of smooth functions on the open box are smooth on the slab. -/
theorem contDiffOn_atPt_dbox (hf : ContDiffOn ℝ ∞ f (dbox T S)) (ht : t ∈ Ioo 0 T) :
    ContDiffOn ℝ ∞ (fun y => f (atPt t y)) (slab S) :=
  hf.comp (contDiff_atPt t).contDiffOn fun _ hz => atPt_mem_dbox ht hz

/-- `∂_v (f ∘ atPt t) = (∂_v f) ∘ atPt t`. -/
theorem fderiv_atPt (hf : ContDiffOn ℝ ∞ f (dbox T S)) (ht : t ∈ Ioo 0 T) (hz : z ∈ slab S)
    (v : HPlane) :
    fderiv ℝ (fun y => f (atPt t y)) z v = fderiv ℝ f (atPt t z) (inST v) := by
  have h1 : DifferentiableAt ℝ f (atPt t z) :=
    (hf.contDiffAt ((isOpen_dbox T S).mem_nhds (atPt_mem_dbox ht hz))).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun y => f (atPt t y)) ((fderiv ℝ f (atPt t z)).comp inST) z :=
    h1.hasFDerivAt.comp z (hasFDerivAt_atPt t z)
  rw [h2.fderiv]
  rfl

/-- The Laplacian commutes with the restriction to an interior time. -/
theorem lap_atPt (hf : ContDiffOn ℝ ∞ f (dbox T S)) (ht : t ∈ Ioo 0 T) (hz : z ∈ slab S) :
    lap ex (fun y => f (atPt t y)) z = lap dx f (atPt t z) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (fun y => fderiv ℝ (fun w => f (atPt t w)) y (ex j)) =ᶠ[𝓝 z]
      fun y => fderiv ℝ f (atPt t y) (dx j) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ : IsOpen (slab S)).mem_nhds hz] with y hy
      using fderiv_atPt hf ht hy (ex j)
  rw [he.fderiv_eq]
  exact fderiv_atPt ((hf.fderiv_of_isOpen (isOpen_dbox T S) (by simp)).clm_apply
    contDiffOn_const) ht hz (ex j)

/-- `𝐃_v` commutes with the restriction to an interior time. -/
theorem covD_atPt (hf : ContDiffOn ℝ ∞ φ (dbox T S)) (ht : t ∈ Ioo 0 T) (hz : z ∈ slab S)
    (v : HPlane) : covD (A.atT t) v (atTime φ t) z = covD A (inST v) φ (atPt t z) := by
  have h : fderiv ℝ (atTime φ t) z v = fderiv ℝ φ (atPt t z) (inST v) := fderiv_atPt hf ht hz v
  rw [covD_apply, covD_apply, h]
  rfl

/-- `𝐃_u 𝐃_v` commutes with the restriction to an interior time. -/
theorem covD_covD_atPt (hA : ContDiffOn ℝ ∞ A (dbox T S)) (hf : ContDiffOn ℝ ∞ φ (dbox T S))
    (ht : t ∈ Ioo 0 T) (hz : z ∈ slab S) (u v : HPlane) :
    covD (A.atT t) u (covD (A.atT t) v (atTime φ t)) z =
      covD A (inST u) (covD A (inST v) φ) (atPt t z) := by
  have he : covD (A.atT t) v (atTime φ t) =ᶠ[𝓝 z] atTime (covD A (inST v) φ) t := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ : IsOpen (slab S)).mem_nhds hz] with y hy
      using covD_atPt hf ht hy v
  rw [covD_congr_of_eventuallyEq he]
  exact covD_atPt (contDiffOn_covD (isOpen_dbox T S) hA hf (inST v)) ht hz u

/-- The curvature commutes with the restriction to an interior time. -/
theorem curv_atPt (hA : ContDiffOn ℝ ∞ A (dbox T S)) (ht : t ∈ Ioo 0 T) (hz : z ∈ slab S)
    (v u : HPlane) : curv (A.atT t) v u z = curv A (inST v) (inST u) (atPt t z) := by
  have h : ∀ w w' : HPlane, fderiv ℝ (fun y => A.atT t y w) z w' =
      fderiv ℝ (fun q => A q (inST w)) (atPt t z) (inST w') := fun w w' =>
    fderiv_atPt (f := fun q => A q (inST w)) (hA.clm_apply contDiffOn_const) ht hz w'
  rw [curv_apply, curv_apply, h, h]

/-- Derivatives of the curvature commute with the restriction to an interior time. -/
theorem fderiv_curv_atPt (hA : ContDiffOn ℝ ∞ A (dbox T S)) (ht : t ∈ Ioo 0 T)
    (hz : z ∈ slab S) (v u p : HPlane) : fderiv ℝ (curv (A.atT t) v u) z p =
      fderiv ℝ (curv A (inST v) (inST u)) (atPt t z) (inST p) := by
  have he : curv (A.atT t) v u =ᶠ[𝓝 z] fun y => curv A (inST v) (inST u) (atPt t y) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ : IsOpen (slab S)).mem_nhds hz] with y hy
      using curv_atPt hA ht hy v u
  rw [he.fderiv_eq]
  exact fderiv_atPt (contDiffOn_curv (isOpen_dbox T S) hA _ _) ht hz p

/-! ### Slices at a heat-time -/

section AtS

variable {s : ℝ} {w : HPlane}

private theorem mem_dbox_atS (hs : s ∈ Ioo 0 S) (hw : w ∈ slab T) : (s, w) ∈ dbox T S :=
  ⟨hs, hw⟩

/-- `∂_v (f (s, ·)) = (∂_v f)(s, ·)`. -/
theorem fderiv_atS (hf : ContDiffOn ℝ ∞ f (dbox T S)) (hs : s ∈ Ioo 0 S) (hw : w ∈ slab T)
    (v : HPlane) : fderiv ℝ (fun y => f (s, y)) w v = fderiv ℝ f (s, w) (0, v) := by
  have h1 : DifferentiableAt ℝ f (s, w) :=
    (hf.contDiffAt ((isOpen_dbox T S).mem_nhds (mem_dbox_atS hs hw))).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun y => f (s, y))
      ((fderiv ℝ f (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ HPlane)) w :=
    h1.hasFDerivAt.comp w (hasFDerivAt_prodMk_right s w)
  rw [h2.fderiv]
  rfl

/-- `𝐃_v` commutes with the restriction to a heat-time. -/
theorem covD_atS (hf : ContDiffOn ℝ ∞ φ (dbox T S)) (hs : s ∈ Ioo 0 S) (hw : w ∈ slab T)
    (v : HPlane) : covD (A.atS s) v (fun y => φ (s, y)) w = covD A (0, v) φ (s, w) := by
  rw [covD_apply, covD_apply, fderiv_atS hf hs hw]
  rfl

/-- `𝐃_v 𝐃_v` commutes with the restriction to a heat-time. -/
theorem covD_covD_atS (hA : ContDiffOn ℝ ∞ A (dbox T S)) (hf : ContDiffOn ℝ ∞ φ (dbox T S))
    (hs : s ∈ Ioo 0 S) (hw : w ∈ slab T) (v : HPlane) :
    covD (A.atS s) v (covD (A.atS s) v fun y => φ (s, y)) w =
      covD A (0, v) (covD A (0, v) φ) (s, w) := by
  have he : covD (A.atS s) v (fun y => φ (s, y)) =ᶠ[𝓝 w] fun y => covD A (0, v) φ (s, y) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ : IsOpen (slab T)).mem_nhds hw] with y hy
      using covD_atS hf hs hy v
  rw [covD_congr_of_eventuallyEq he]
  exact covD_atS (contDiffOn_covD (isOpen_dbox T S) hA hf (0, v)) hs hw v

/-- The curvature commutes with the restriction to a heat-time. -/
theorem curv_atS (hA : ContDiffOn ℝ ∞ A (dbox T S)) (hs : s ∈ Ioo 0 S) (hw : w ∈ slab T)
    (v u : HPlane) : curv (A.atS s) v u w = curv A (0, v) (0, u) (s, w) := by
  have h : ∀ a b : HPlane, fderiv ℝ (fun y => A.atS s y a) w b =
      fderiv ℝ (fun q => A q (0, a)) (s, w) (0, b) := fun a b =>
    fderiv_atS (f := fun q => A q (0, a)) (hA.clm_apply contDiffOn_const) hs hw b
  rw [curv_apply, curv_apply, h, h]

/-- Derivatives of the curvature commute with the restriction to a heat-time. -/
theorem fderiv_curv_atS (hA : ContDiffOn ℝ ∞ A (dbox T S)) (hs : s ∈ Ioo 0 S)
    (hw : w ∈ slab T) (v u p : HPlane) : fderiv ℝ (curv (A.atS s) v u) w p =
      fderiv ℝ (curv A (0, v) (0, u)) (s, w) (0, p) := by
  have he : curv (A.atS s) v u =ᶠ[𝓝 w] fun y => curv A (0, v) (0, u) (s, y) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ : IsOpen (slab T)).mem_nhds hw] with y hy
      using curv_atS hA hs hy v u
  rw [he.fderiv_eq]
  exact fderiv_atS (contDiffOn_curv (isOpen_dbox T S) hA _ _) hs hw p

end AtS

end Magnetic
