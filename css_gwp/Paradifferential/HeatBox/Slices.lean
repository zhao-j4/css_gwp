module

public import css_gwp.Paradifferential.Box.Basic
public import css_gwp.Paradifferential.HeatBox.Solve

/-!
# The box and its slices (auxiliary file for `HeatBox`)

Topology of the box `[0, S] × [0, T] × ℝ²`, and the derivatives `dBox` computed on the slices.
-/

open MeasureTheory Set Filter Topology Magnetic.LinEvo
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.HeatBox

variable {T S : ℝ}

/-! ### The box -/

/-- The open box is dense in the closed box. -/
lemma subset_closure_box (hT : 0 < T) (hS : 0 < S) :
    dboxClosed T S ⊆ closure (Magnetic.dbox T S) := by
  change _ ⊆ closure (Ioo 0 S ×ˢ (Ioo 0 T ×ˢ (univ : Set Plane)))
  rw [closure_prod_eq, closure_prod_eq, closure_Ioo hS.ne, closure_Ioo hT.ne, closure_univ]
  exact Subset.rfl

/-! ### Derivatives on the slices -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : DSpace → F}

/-- The chain rule for an affine slice of the box. -/
lemma dSlab_comp {R : ℝ} (hR : 0 < R) (hg : ContDiffOn ℝ ∞ g (dboxClosed T S))
    {φ : HPlane → DSpace} {L : HPlane →L[ℝ] DSpace} (hφ : ∀ w, HasFDerivAt φ L w)
    (hm : MapsTo φ (Icc 0 R ×ˢ univ) (dboxClosed T S)) (i : Option (Fin 2)) {z : HPlane}
    (hz : z ∈ Icc 0 R ×ˢ (univ : Set Plane)) :
    dSlab R i (fun w => g (φ w)) z = fderivWithin ℝ g (dboxClosed T S) (φ z) (L (etx i)) := by
  have h1 : HasFDerivWithinAt g (fderivWithin ℝ g (dboxClosed T S) (φ z)) (dboxClosed T S)
      (φ z) := (hg.differentiableOn (by simp) _ (hm hz)).hasFDerivWithinAt
  have h2 := h1.comp z (hφ z).hasFDerivWithinAt hm
  unfold dSlab
  rw [show (fun w => g (φ w)) = g ∘ φ from rfl,
    h2.fderivWithin (uniqueDiffOn_closedSlab hR z hz)]
  rfl

/-- The `s` derivative on the slice at time `t`. -/
lemma dBox_s (hS : 0 < S) (hg : ContDiffOn ℝ ∞ g (dboxClosed T S)) {t : ℝ} (ht : t ∈ Icc 0 T)
    {z : HPlane} (hz : z ∈ Icc 0 S ×ˢ (univ : Set Plane))
    (hc : ContDiffOn ℝ ∞ (fun w : HPlane => g (w.1, (t, w.2))) (Icc 0 S ×ˢ univ)) :
    Magnetic.dBox T S none g (z.1, (t, z.2)) =
      tderiv S (fun w => g (w.1, (t, w.2))) z := by
  rw [tderiv_eqOn_closed hS hc hz]
  refine (dSlab_comp (φ := fun w => (w.1, (t, w.2)))
    (L := (ContinuousLinearMap.fst ℝ ℝ Plane).prod
      ((0 : HPlane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ Plane))) hS hg
    (fun w => hasFDerivAt_fst.prodMk ((hasFDerivAt_const t w).prodMk hasFDerivAt_snd))
    (fun w hw => ⟨hw.1, ht, mem_univ _⟩) none hz).symm

/-- The `t` derivative on the slice at heat-time `s`. -/
lemma dBox_t (hT : 0 < T) (hg : ContDiffOn ℝ ∞ g (dboxClosed T S)) {s : ℝ} (hs : s ∈ Icc 0 S)
    {z : HPlane} (hz : z ∈ Icc 0 T ×ˢ (univ : Set Plane))
    (hc : ContDiffOn ℝ ∞ (fun w : HPlane => g (s, w)) (Icc 0 T ×ˢ univ)) :
    Magnetic.dBox T S (some none) g (s, z) = tderiv T (fun w => g (s, w)) z := by
  rw [tderiv_eqOn_closed hT hc hz]
  exact (dSlab_comp (φ := fun w => (s, w)) (L := ContinuousLinearMap.inr ℝ ℝ HPlane) hT hg
    (fun w => hasFDerivAt_prodMk_right s w) (fun w hw => ⟨hs, hw⟩) none hz).symm

/-- The spatial derivatives on the slices. -/
lemma dBox_x (hT : 0 < T) (hg : ContDiffOn ℝ ∞ g (dboxClosed T S)) {s t : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 T) (j : Fin 2) (x : Plane) :
    Magnetic.dBox T S (some (some j)) g (s, (t, x)) =
      fderiv ℝ (fun y => g (s, (t, y))) x (e j) := by
  have hc : ContDiffOn ℝ ∞ (fun w : HPlane => g (s, w)) (Icc 0 T ×ˢ univ) :=
    hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun w hw => ⟨hs, hw⟩
  have hz : (t, x) ∈ Icc 0 T ×ˢ (univ : Set Plane) := ⟨ht, mem_univ x⟩
  refine (Eq.trans ?_ (sderiv_eqOn_closed hc j hz).symm)
  exact (dSlab_comp (φ := fun w => (s, w)) (L := ContinuousLinearMap.inr ℝ ℝ HPlane) hT hg
    (fun w => hasFDerivAt_prodMk_right s w) (fun w hw => ⟨hs, hw⟩) (some j) hz).symm

/-- The space slices of a function smooth on the closed box are smooth. -/
lemma contDiff_box_slice (hg : ContDiffOn ℝ ∞ g (dboxClosed T S)) {s t : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ fun y => g (s, (t, y)) :=
  contDiffOn_univ.1 (hg.comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
    fun y _ => ⟨hs, ht, mem_univ y⟩)

/-- The spatial Laplacian on the open box. -/
lemma lap_dx_eq (hT : 0 < T) (hS : 0 < S) {w : DSpace → ℂ}
    (hw : ContDiffOn ℝ ∞ w (dboxClosed T S)) {s t : ℝ} {x : Plane}
    (hz : (s, (t, x)) ∈ Magnetic.dbox T S) :
    lap dx w (s, (t, x)) = pd 0 (pd 0 fun y => w (s, (t, y))) x +
      pd 1 (pd 1 fun y => w (s, (t, y))) x := by
  have hs : s ∈ Icc 0 S := Ioo_subset_Icc_self hz.1
  have ht : t ∈ Icc 0 T := Ioo_subset_Icc_self hz.2.1
  have key : ∀ j : Fin 2, fderiv ℝ (fun y => fderiv ℝ w y (dx j)) (s, (t, x)) (dx j)
      = pd j (pd j fun y => w (s, (t, y))) x := by
    intro j
    have h1 : (fun y => fderiv ℝ w y (dx j)) =ᶠ[𝓝 (s, (t, x))]
        Magnetic.dBox T S (some (some j)) w := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with y hy
      exact (dBox_eq (some (some j)) hy).symm
    have h2 : (fun y => Magnetic.dBox T S (some (some j)) w (s, (t, y)))
        = pd j fun y => w (s, (t, y)) := funext fun y => dBox_x hT hw hs ht j y
    rw [h1.fderiv_eq]
    refine (dBox_eq (some (some j)) hz).symm.trans ?_
    rw [dBox_x hT (contDiffOn_dBox hT hS hw _) hs ht, h2]
    rfl
  unfold lap
  rw [Fin.sum_univ_two, key, key]

end Magnetic.HeatBox
