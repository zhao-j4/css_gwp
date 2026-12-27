module

public import css_gwp.Paradifferential.Defs
public import css_gwp.Tension.Defs
public import css_gwp.Tension.Slice.Primitive
public import css_gwp.Paradifferential.Box.Basic
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The restriction of a smooth solution of (dP-CSS) to a fixed time

The derivatives in `(s, x)` of the restriction to a time `t ∈ [0, T]` are derivatives within the
closed box. Hence they are continuous in `t`, and the equations of (dP) hold at the times `t = 0`
and `t = T` as well.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The inclusion `(s, x) ↦ (s, (t, x))`. -/
@[expose] def atPt (t : ℝ) (z : HPlane) : DSpace := (z.1, (t, z.2))

/-- The derivative of `atPt t`. -/
@[expose] noncomputable def inST : HPlane →L[ℝ] DSpace :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inr ℝ ℝ Plane)

/-- The covariant derivative of `f`, computed within the closed box. -/
@[expose] noncomputable def boxCovD (T S : ℝ) (A : DConn) (v : HPlane) (f : DSpace → ℂ)
    (w : DSpace) :
    ℂ :=
  fderivWithin ℝ f (dboxClosed T S) w (inST v) - Complex.I * (A w (inST v) : ℂ) * f w

/-- The curvature of `A`, computed within the closed box. -/
@[expose] noncomputable def boxCurv (T S : ℝ) (A : DConn) (v u : HPlane) (w : DSpace) : ℝ :=
  fderivWithin ℝ (fun q => A q (inST u)) (dboxClosed T S) w (inST v) -
    fderivWithin ℝ (fun q => A q (inST v)) (dboxClosed T S) w (inST u)

section

variable {T S t : ℝ} {A : DConn} {φ : DSpace → ℂ}

theorem atPt_mem_closed (ht : t ∈ Icc 0 T) {z : HPlane} (hz : z ∈ clSlab S) :
    atPt t z ∈ dboxClosed T S :=
  ⟨hz.1, ht, mem_univ _⟩

theorem slab_subset_clSlab : slab S ⊆ clSlab S := prod_mono Ioo_subset_Icc_self Subset.rfl

theorem contDiff_atPt (t : ℝ) : ContDiff ℝ ∞ (atPt t) :=
  contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)

/-- Composition with `atPt t` preserves smoothness up to the boundary. -/
theorem contDiffOn_comp_atPt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : DSpace → F}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ ∞ (fun z => f (atPt t z)) (clSlab S) :=
  hf.comp (contDiff_atPt t).contDiffOn fun _ hz => atPt_mem_closed ht hz

theorem hasFDerivAt_atPt (t : ℝ) (z : HPlane) : HasFDerivAt (atPt t) inST z := by
  have h : atPt t = fun z => (0, (t, 0)) + inST z := by
    funext z
    ext <;> simp [atPt, inST]
  rw [h]
  exact inST.hasFDerivAt.const_add _

/-- Derivatives in `(s, x)` on the open slab are derivatives within the closed box. -/
theorem fderiv_comp_atPt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : DSpace → F}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (ht : t ∈ Icc 0 T) {z : HPlane} (hz : z ∈ slab S)
    (v : HPlane) : fderiv ℝ (fun y => f (atPt t y)) z v =
      fderivWithin ℝ f (dboxClosed T S) (atPt t z) (inST v) := by
  have hm : MapsTo (atPt t) (slab S) (dboxClosed T S) := fun y hy =>
    atPt_mem_closed ht (slab_subset_clSlab hy)
  have h1 := (hf.differentiableOn (by simp) _ (hm hz)).hasFDerivWithinAt
  have h2 := h1.comp z (hasFDerivAt_atPt t z).hasFDerivWithinAt hm
  have h3 : HasFDerivAt (fun y => f (atPt t y))
      ((fderivWithin ℝ f (dboxClosed T S) (atPt t z)).comp inST) z :=
    h2.hasFDerivAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
  rw [h3.fderiv]
  rfl

/-- Derivatives in `x` of a slice are derivatives within the closed box. -/
theorem fderiv_dslice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : DSpace → F}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (ht : t ∈ Icc 0 T) {s : ℝ} (hs : s ∈ Icc 0 S)
    (x v : Plane) : fderiv ℝ (dslice f t s) x v =
      fderivWithin ℝ f (dboxClosed T S) (atPt t (s, x)) (inST (0, v)) := by
  have hm : MapsTo (fun y : Plane => atPt t (s, y)) univ (dboxClosed T S) := fun y _ =>
    ⟨hs, ht, mem_univ _⟩
  have h1 := (hf.differentiableOn (by simp) _ (hm (mem_univ x))).hasFDerivWithinAt
  have h0 : HasFDerivAt (fun y : Plane => atPt t (s, y))
      (inST.comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
    (hasFDerivAt_atPt t (s, x)).comp x (hasFDerivAt_prodMk_right s x)
  have h2 := h1.comp x h0.hasFDerivWithinAt hm
  rw [(hasFDerivWithinAt_univ.1 h2 : HasFDerivAt (dslice f t s) _ x).fderiv]
  rfl

/-- The covariant derivative within the closed box is smooth there. -/
theorem contDiffOn_boxCovD (hT : 0 < T) (hS : 0 < S) (hA : ContDiffOn ℝ ∞ A (dboxClosed T S))
    {f : DSpace → ℂ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (v : HPlane) :
    ContDiffOn ℝ ∞ (boxCovD T S A v f) (dboxClosed T S) := by
  refine ((hf.fderivWithin (uniqueDiffOn_dboxClosed hT hS) (by simp)).clm_apply
    contDiffOn_const).sub ((contDiffOn_const.mul ?_).mul hf)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)

/-- The curvature within the closed box is smooth there. -/
theorem contDiffOn_boxCurv (hT : 0 < T) (hS : 0 < S) (hA : ContDiffOn ℝ ∞ A (dboxClosed T S))
    (v u : HPlane) : ContDiffOn ℝ ∞ (boxCurv T S A v u) (dboxClosed T S) := by
  have h : ∀ w w' : HPlane, ContDiffOn ℝ ∞
      (fun q => fderivWithin ℝ (fun q => A q (inST w)) (dboxClosed T S) q (inST w'))
      (dboxClosed T S) := fun w w' =>
    ((hA.clm_apply contDiffOn_const).fderivWithin (uniqueDiffOn_dboxClosed hT hS)
      (by simp)).clm_apply contDiffOn_const
  exact (h u v).sub (h v u)

/-- `𝐃_v` commutes with the restriction to the time `t`. -/
theorem covD_atT (hφ : ContDiffOn ℝ ∞ φ (dboxClosed T S)) (ht : t ∈ Icc 0 T) {z : HPlane}
    (hz : z ∈ slab S) (v : HPlane) :
    covD (A.atT t) v (atTime φ t) z = boxCovD T S A v φ (atPt t z) := by
  have h := fderiv_comp_atPt hφ ht hz v
  change fderiv ℝ (fun y => φ (atPt t y)) z v - _ = _
  rw [h]
  rfl

/-- `𝐃_u 𝐃_v` commutes with the restriction to the time `t`. -/
theorem covD_covD_atT (hT : 0 < T) (hS : 0 < S) (hA : ContDiffOn ℝ ∞ A (dboxClosed T S))
    (hφ : ContDiffOn ℝ ∞ φ (dboxClosed T S)) (ht : t ∈ Icc 0 T) {z : HPlane} (hz : z ∈ slab S)
    (u v : HPlane) : covD (A.atT t) u (covD (A.atT t) v (atTime φ t)) z =
      boxCovD T S A u (boxCovD T S A v φ) (atPt t z) := by
  have he : covD (A.atT t) v (atTime φ t) =ᶠ[𝓝 z] atTime (boxCovD T S A v φ) t := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ : IsOpen (slab S)).mem_nhds hz] with y hy
      using covD_atT hφ ht hy v
  rw [covD_congr_of_eventuallyEq he]
  exact covD_atT (contDiffOn_boxCovD hT hS hA hφ v) ht hz u

/-- The curvature commutes with the restriction to the time `t`. -/
theorem curv_atT (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) (ht : t ∈ Icc 0 T) {z : HPlane}
    (hz : z ∈ slab S) (v u : HPlane) : curv (A.atT t) v u z = boxCurv T S A v u (atPt t z) := by
  have h : ∀ w w' : HPlane, fderiv ℝ (fun y => A.atT t y w) z w' =
      fderivWithin ℝ (fun q => A q (inST w)) (dboxClosed T S) (atPt t z) (inST w') := fun w w' =>
    fderiv_comp_atPt (f := fun q => A q (inST w)) (hA.clm_apply contDiffOn_const) ht hz w'
  rw [curv_apply, h, h]
  rfl

/-- Derivatives of the curvature commute with the restriction to the time `t`. -/
theorem fderiv_curv_atT (hT : 0 < T) (hS : 0 < S) (hA : ContDiffOn ℝ ∞ A (dboxClosed T S))
    (ht : t ∈ Icc 0 T) {z : HPlane} (hz : z ∈ slab S) (v u p : HPlane) :
    fderiv ℝ (curv (A.atT t) v u) z p =
      fderivWithin ℝ (boxCurv T S A v u) (dboxClosed T S) (atPt t z) (inST p) := by
  have he : curv (A.atT t) v u =ᶠ[𝓝 z] fun y => boxCurv T S A v u (atPt t y) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ : IsOpen (slab S)).mem_nhds hz] with y hy
      using curv_atT hA ht hy v u
  rw [he.fderiv_eq]
  exact fderiv_comp_atPt (contDiffOn_boxCurv hT hS hA v u) ht hz p

end

/-! ### The equations -/

section

variable {lam T S t : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- A continuous function on the closed box which vanishes on the open box vanishes. -/
private theorem eqOn_zero_box {F : Type*} [NormedAddCommGroup F] (hT : 0 < T) (hS : 0 < S)
    {G : DSpace → F} (hc : ContinuousOn G (dboxClosed T S)) (h0 : ∀ w ∈ dbox T S, G w = 0) :
    ∀ w ∈ dboxClosed T S, G w = 0 := by
  have hcl : dboxClosed T S ⊆ closure (dbox T S) := by
    unfold dboxClosed dbox slab
    rw [closure_prod_eq, closure_prod_eq, closure_Ioo hS.ne, closure_Ioo hT.ne, closure_univ]
  exact EqOn.of_subset_closure (g := fun _ => 0) h0 hc continuousOn_const
    (dbox_subset_closed T S) hcl

private theorem boxCovD_eq_covD {f : DSpace → ℂ} {w : DSpace} (hw : w ∈ dbox T S) (v : HPlane) :
    boxCovD T S A v f w = covD A (inST v) f w := by
  have hn : dboxClosed T S ∈ 𝓝 w :=
    mem_of_superset ((isOpen_dbox T S).mem_nhds hw) (dbox_subset_closed T S)
  rw [boxCovD, fderivWithin_of_mem_nhds hn, covD_apply]

private theorem boxCurv_eq_curv {w : DSpace} (hw : w ∈ dbox T S) (v u : HPlane) :
    boxCurv T S A v u w = curv A (inST v) (inST u) w := by
  have hn : dboxClosed T S ∈ 𝓝 w :=
    mem_of_superset ((isOpen_dbox T S).mem_nhds hw) (dbox_subset_closed T S)
  rw [boxCurv, fderivWithin_of_mem_nhds hn, fderivWithin_of_mem_nhds hn, curv_apply]

private theorem inST_es : inST es = ds := rfl

private theorem inST_ex (j : Fin 2) : inST (ex j) = dx j := rfl

/-- The covariant heat equation (dP-φ) at a fixed time `t ∈ [0, T]`. -/
theorem IsSmoothDP.parOp_atT (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (ht : t ∈ Icc 0 T) : ∀ z ∈ slab S, parOp (A.atT t) (atTime φ t) z = 0 := by
  intro z hz
  set G : DSpace → ℂ := fun w => boxCovD T S A es φ w -
    ∑ j, boxCovD T S A (ex j) (boxCovD T S A (ex j) φ) w
    with hG
  have hb := fun v => contDiffOn_boxCovD hT hS h.smooth_A h.smooth_φ v
  have hGc : ContinuousOn G (dboxClosed T S) :=
    (hb es).continuousOn.sub (continuousOn_finsetSum _ fun j _ =>
      (contDiffOn_boxCovD hT hS h.smooth_A (hb (ex j)) (ex j)).continuousOn)
  have h0 : ∀ w ∈ dbox T S, G w = 0 := by
    intro w hw
    have h2 : ∀ j, boxCovD T S A (ex j) (boxCovD T S A (ex j) φ) w =
        covD A (dx j) (covD A (dx j) φ) w := by
      intro j
      have he : boxCovD T S A (ex j) φ =ᶠ[𝓝 w] covD A (dx j) φ := by
        filter_upwards [(isOpen_dbox T S).mem_nhds hw] with y hy using boxCovD_eq_covD hy _
      rw [boxCovD_eq_covD hw, covD_congr_of_eventuallyEq he, inST_ex]
    simp only [hG, h2, boxCovD_eq_covD hw es, inST_es]
    exact (h.heat w hw).scalar
  have := eqOn_zero_box hT hS hGc h0 _ (atPt_mem_closed ht (slab_subset_clSlab hz))
  rw [parOp, covLap, covD_atT h.smooth_φ ht hz]
  simp only [covD_covD_atT hT hS h.smooth_A h.smooth_φ ht hz]
  exact this

/-- The Yang–Mills heat flow (dP-A) at a fixed time `t ∈ [0, T]`. -/
theorem IsSmoothDP.ym_atT (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (ht : t ∈ Icc 0 T) : ∀ z ∈ slab S, ∀ j, curv (A.atT t) es (ex j) z =
      ∑ l, fderiv ℝ (curv (A.atT t) (ex l) (ex j)) z (ex l) := by
  intro z hz j
  set G : DSpace → ℝ := fun w => boxCurv T S A es (ex j) w -
    ∑ l, fderivWithin ℝ (boxCurv T S A (ex l) (ex j)) (dboxClosed T S) w (inST (ex l)) with hG
  have hb := fun v u => contDiffOn_boxCurv (A := A) hT hS h.smooth_A v u
  have hGc : ContinuousOn G (dboxClosed T S) :=
    (hb _ _).continuousOn.sub (continuousOn_finsetSum _ fun l _ =>
      (((hb _ _).fderivWithin (m := ∞) (uniqueDiffOn_dboxClosed hT hS) (by simp)).clm_apply
        contDiffOn_const).continuousOn)
  have h0 : ∀ w ∈ dbox T S, G w = 0 := by
    intro w hw
    have hn : dboxClosed T S ∈ 𝓝 w :=
      mem_of_superset ((isOpen_dbox T S).mem_nhds hw) (dbox_subset_closed T S)
    have h2 : ∀ l, fderivWithin ℝ (boxCurv T S A (ex l) (ex j)) (dboxClosed T S) w (inST (ex l)) =
        fderiv ℝ (curv A (dx l) (dx j)) w (dx l) := by
      intro l
      have he : boxCurv T S A (ex l) (ex j) =ᶠ[𝓝 w] curv A (dx l) (dx j) := by
        filter_upwards [(isOpen_dbox T S).mem_nhds hw] with y hy using boxCurv_eq_curv hy _ _
      rw [fderivWithin_of_mem_nhds hn, he.fderiv_eq, inST_ex]
    simp only [hG]
    rw [Finset.sum_congr rfl fun l _ => h2 l, boxCurv_eq_curv hw, inST_es, inST_ex, sub_eq_zero]
    exact (h.heat w hw).gauge (some j)
  have := eqOn_zero_box hT hS hGc h0 _ (atPt_mem_closed ht (slab_subset_clSlab hz))
  rw [curv_atT h.smooth_A ht hz]
  simp only [fderiv_curv_atT hT hS h.smooth_A ht hz]
  exact sub_eq_zero.1 this

end

end Magnetic
