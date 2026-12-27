module

public import css_gwp.Paradifferential.Box
public import css_gwp.Magnetic.Covariant.Iterated
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Space derivatives on the slices of the box

`spaceD l f` is `∂_l f`, computed on the slice `x ↦ f (s, (t, x))`. It agrees with the one-sided
derivative on the closed box and with `fderiv` on the open box.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Space derivatives on the slices -/

/-- The derivative `∂_l f` in space, computed on the slice `x ↦ f (s, (t, x))`. It makes
sense on the closed box. -/
@[expose] noncomputable def spaceD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : Fin 2) (f : DSpace → F) (p : DSpace) : F :=
  fderiv ℝ (fun y : Plane => f (p.1, (p.2.1, y))) p.2.2 (e l)

section SpaceD

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T S : ℝ} {f g : DSpace → F}

/-- The inclusion of a slice. -/
theorem contDiff_sliceMap (s t : ℝ) : ContDiff ℝ ∞ fun y : Plane => ((s, (t, y)) : DSpace) :=
  contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)

/-- The space slices of a function which is smooth on the closed box are smooth. -/
theorem contDiff_boxSlice (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s t : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ fun y : Plane => f (s, (t, y)) :=
  contDiffOn_univ.1 (hf.comp (contDiff_sliceMap s t).contDiffOn
    fun y _ => ⟨hs, ht, mem_univ y⟩)

/-- The derivative of the inclusion of a slice. -/
theorem hasFDerivAt_sliceMap (s t : ℝ) (x : Plane) :
    HasFDerivAt (fun y : Plane => ((s, (t, y)) : DSpace))
      ((ContinuousLinearMap.inr ℝ ℝ HPlane).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
  (hasFDerivAt_prodMk_right (𝕜 := ℝ) s (t, x)).comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)

/-- On the closed box the slice derivative is the one-sided derivative `dBox`. -/
theorem spaceD_eqOn (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (l : Fin 2) :
    EqOn (spaceD l f) (dBox T S (some (some l)) f) (dboxClosed T S) := by
  rintro ⟨s, t, x⟩ ⟨hs, ht, -⟩
  have h1 := (hf.differentiableOn (by simp) (s, (t, x)) ⟨hs, ht, mem_univ x⟩).hasFDerivWithinAt
  have hmap : MapsTo (fun y : Plane => ((s, (t, y)) : DSpace)) univ (dboxClosed T S) :=
    fun y _ => ⟨hs, ht, mem_univ y⟩
  have h2 := h1.comp x (hasFDerivAt_sliceMap s t x).hasFDerivWithinAt hmap
  change fderiv ℝ (f ∘ fun y : Plane => ((s, (t, y)) : DSpace)) x (e l) = _
  rw [(hasFDerivWithinAt_univ.1 h2).fderiv]
  rfl

/-- At a point of differentiability the slice derivative is the partial derivative. -/
theorem spaceD_eq_fderiv {p : DSpace} (hf : DifferentiableAt ℝ f p) (l : Fin 2) :
    spaceD l f p = fderiv ℝ f p (dx l) := by
  obtain ⟨s, t, x⟩ := p
  have h := hf.hasFDerivAt.comp x (hasFDerivAt_sliceMap s t x)
  change fderiv ℝ (f ∘ fun y : Plane => ((s, (t, y)) : DSpace)) x (e l) = _
  rw [h.fderiv]
  rfl

/-- The slice derivative of a function smooth on the closed box is smooth there. -/
theorem contDiffOn_spaceD (hT : 0 < T) (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (l : Fin 2) : ContDiffOn ℝ ∞ (spaceD l f) (dboxClosed T S) :=
  ((hf.fderivWithin (uniqueDiffOn_dboxClosed hT hS) (by simp)).clm_apply contDiffOn_const).congr
    (spaceD_eqOn hf l)

/-- `HinfBox` is stable under space derivatives. -/
theorem HinfBox.spaceD (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) (l : Fin 2) :
    HinfBox T S (Magnetic.spaceD l f) :=
  (hf.dBox hT hS (some (some l))).congr (spaceD_eqOn hf.1 l)

/-- A function smooth on the closed box is differentiable at the points of the open box. -/
theorem differentiableAt_of_dbox (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {z : DSpace}
    (hz : z ∈ dbox T S) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (mem_of_superset ((isOpen_dbox T S).mem_nhds hz)
    (dbox_subset_closed T S))).differentiableAt (by simp)

/-- On the open box `∂_l f` is the slice derivative, in a neighbourhood of each point. -/
theorem fderiv_dx_eventuallyEq (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {z : DSpace}
    (hz : z ∈ dbox T S) (l : Fin 2) :
    (fun w => fderiv ℝ f w (dx l)) =ᶠ[𝓝 z] Magnetic.spaceD l f := by
  filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
  exact (spaceD_eq_fderiv (differentiableAt_of_dbox hf hw) l).symm

/-- Second space derivatives on the open box. -/
theorem fderiv_dx_dx (hT : 0 < T) (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    {z : DSpace} (hz : z ∈ dbox T S) (l : Fin 2) :
    fderiv ℝ (fun w => fderiv ℝ f w (dx l)) z (dx l) =
      Magnetic.spaceD l (Magnetic.spaceD l f) z := by
  rw [(fderiv_dx_eventuallyEq hf hz l).fderiv_eq]
  exact (spaceD_eq_fderiv (differentiableAt_of_dbox (contDiffOn_spaceD hT hS hf l) hz) l).symm

/-- The Laplacian in space on the open box, as a sum of slice derivatives. -/
theorem lap_dx_eq (hT : 0 < T) (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    {z : DSpace} (hz : z ∈ dbox T S) :
    lap dx f z = ∑ l, Magnetic.spaceD l (Magnetic.spaceD l f) z :=
  Finset.sum_congr rfl fun l _ => fderiv_dx_dx hT hS hf hz l

end SpaceD

/-- `BoundedHinfDP` only depends on the values on the open box. -/
theorem BoundedHinfDP.congr_dbox {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T S : ℝ}
    {f g : DSpace → F} (hg : BoundedHinfDP T S g) (h : EqOn f g (dbox T S)) :
    BoundedHinfDP T S f := by
  intro J
  obtain ⟨M, hM, hb⟩ := hg J
  refine ⟨M, hM, fun s hs t ht => ?_⟩
  have he : (fun x : Plane => iterD dstx J f (s, (t, x))) =
      fun x => iterD dstx J g (s, (t, x)) :=
    funext fun x => iterD_congr (isOpen_dbox T S) h J ⟨hs, ht, mem_univ x⟩
  rw [he]
  exact hb s hs t ht

end Magnetic
