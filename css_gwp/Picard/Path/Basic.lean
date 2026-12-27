module

public import css_gwp.Picard.Defs
public import css_gwp.Magnetic.Covariant.Iterated
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Paths in `C^∞([0, T]; H^∞)`: derivatives and algebra

The spatial and time derivatives `sderiv`, `tderiv`, which make sense up to the end points of
`[0, T]`, and the stability of `C^∞([0, T]; H^∞)` under sums, linear maps and derivatives.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The spatial derivative, computed on time slices; it makes sense also at `t = 0, T`. -/
@[expose] noncomputable def sderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 2) (f : HPlane → F) (z : HPlane) : F :=
  fderiv ℝ (fun y => f (z.1, y)) z.2 (e j)

/-- The time derivative, one-sided at `t = 0, T`. -/
@[expose] noncomputable def tderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (f : HPlane → F) (z : HPlane) : F :=
  derivWithin (fun t => f (t, z.2)) (Icc 0 T) z.1

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {T : ℝ}

/-! ### The slab -/

/-- The open slab is open. -/
theorem isOpen_slab_path (T : ℝ) : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ

/-- The open slab is contained in the closed slab. -/
theorem slab_subset_closed (T : ℝ) : slab T ⊆ Icc 0 T ×ˢ (univ : Set Plane) :=
  prod_mono Ioo_subset_Icc_self Subset.rfl

/-- The closed slab is a neighbourhood of the points of the open slab. -/
theorem closedSlab_mem_nhds {z : HPlane} (hz : z ∈ slab T) :
    Icc 0 T ×ˢ (univ : Set Plane) ∈ 𝓝 z :=
  mem_of_superset ((isOpen_slab_path T).mem_nhds hz) (slab_subset_closed T)

/-- The closed slab has unique derivatives. -/
theorem uniqueDiffOn_closedSlab (hT : 0 < T) : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set Plane)) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc hT) uniqueDiffOn_univ

/-- The time slices of a function smooth on the closed slab are smooth, also at `t = 0, T`. -/
theorem contDiff_slice_closed {n : WithTop ℕ∞} {f : HPlane → F}
    (hf : ContDiffOn ℝ n f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ n (fun x : Plane => f (t, x)) :=
  contDiffOn_univ.1 (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x _ => ⟨ht, mem_univ x⟩)

/-! ### Derivatives within the closed slab -/

/-- The derivative within the closed slab, in the direction `etx i`. -/
@[expose] noncomputable def dSlab (T : ℝ) (i : Option (Fin 2)) (f : HPlane → F) (z : HPlane) : F :=
  fderivWithin ℝ f (Icc 0 T ×ˢ univ) z (etx i)

/-- `dSlab` preserves smoothness on the closed slab. -/
theorem contDiffOn_dSlab (hT : 0 < T) {f : HPlane → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) (i : Option (Fin 2)) :
    ContDiffOn ℝ ∞ (dSlab T i f) (Icc 0 T ×ˢ univ) :=
  (hf.fderivWithin (uniqueDiffOn_closedSlab hT) (by simp)).clm_apply contDiffOn_const

/-- On the open slab `dSlab` is the usual derivative. -/
theorem dSlab_eqOn (i : Option (Fin 2)) (f : HPlane → F) :
    EqOn (dSlab T i f) (iterD etx [i] f) (slab T) := by
  intro z hz
  simp only [dSlab, iterD_cons, iterD_nil, fderivWithin_of_mem_nhds (closedSlab_mem_nhds hz)]

/-- Derivatives of `dSlab T i f` on the open slab are derivatives of `f`. -/
theorem iterD_dSlab_eqOn (i : Option (Fin 2)) (f : HPlane → F) (J : List (Option (Fin 2))) :
    EqOn (iterD etx J (dSlab T i f)) (iterD etx (J ++ [i]) f) (slab T) := by
  rw [iterD_append]
  exact iterD_congr (isOpen_slab_path T) (dSlab_eqOn i f) J

/-- The spatial derivative `sderiv` is `dSlab`, up to the boundary. -/
theorem sderiv_eqOn_closed {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (j : Fin 2) : EqOn (sderiv j f) (dSlab T (some j) f) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t, x⟩ hz
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (Icc 0 T ×ˢ univ) (t, x))
      (Icc 0 T ×ˢ univ) (t, x) :=
    (hf.differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun y : Plane => f (t, y))
      ((fderivWithin ℝ f (Icc 0 T ×ˢ univ) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ Plane)) x := by
    rw [← hasFDerivWithinAt_univ]
    exact h1.comp x (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
      (fun y _ => ⟨hz.1, mem_univ y⟩)
  change fderiv ℝ (fun y => f (t, y)) x (e j) = _
  rw [h2.fderiv]
  rfl

/-- The time derivative `tderiv` is `dSlab`, up to the boundary. -/
theorem tderiv_eqOn_closed (hT : 0 < T) {f : HPlane → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) :
    EqOn (tderiv T f) (dSlab T none f) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t, x⟩ hz
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (Icc 0 T ×ˢ univ) (t, x))
      (Icc 0 T ×ˢ univ) (t, x) :=
    (hf.differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have h0 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Plane)) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
  have h2 : HasDerivWithinAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Plane)) (Icc 0 T) t :=
    h0.hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ => (s, x)) (Icc 0 T) (Icc 0 T ×ˢ (univ : Set Plane)) :=
    fun s hs => ⟨hs, mem_univ x⟩
  have h3 := h1.comp_hasDerivWithinAt t h2 hmaps
  exact h3.derivWithin (uniqueDiffOn_Icc hT t hz.1)

/-- On the open slab the spatial derivative is the derivative in the direction `ex j`. -/
theorem sderiv_eq {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) (j : Fin 2) :
    ∀ z ∈ slab T, sderiv j f z = fderiv ℝ f z (ex j) := by
  intro z hz
  rw [sderiv_eqOn_closed hf j (slab_subset_closed T hz), dSlab_eqOn (some j) f hz]
  rfl

/-- On the open slab the time derivative is the derivative in the direction `es`. -/
theorem tderiv_eq {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) :
    ∀ z ∈ slab T, tderiv T f z = fderiv ℝ f z es := by
  intro z hz
  have hT : 0 < T := hz.1.1.trans hz.1.2
  rw [tderiv_eqOn_closed hT hf (slab_subset_closed T hz), dSlab_eqOn none f hz]
  rfl

/-! ### Linearity of iterated derivatives on open sets -/

section Linear

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {d : ι → E}

/-- Iterated derivatives of a sum. -/
theorem iterD_add_eqOn (hΩ : IsOpen Ω) {f g : E → F} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (J : List ι) :
    EqOn (iterD d J fun z => f z + g z) (fun z => iterD d J f z + iterD d J g z) Ω := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro x hx
    have h1 := ((contDiffOn_iterD hΩ hf d J).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    have h2 := ((contDiffOn_iterD hΩ hg d J).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    simp only [iterD_cons]
    rw [(ih.eventuallyEq_of_mem (hΩ.mem_nhds hx)).fderiv_eq, fderiv_fun_add h1 h2]
    rfl

/-- Iterated derivatives commute with continuous linear maps. -/
theorem iterD_clm_eqOn (hΩ : IsOpen Ω) {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) (L : F →L[ℝ] G)
    (J : List ι) : EqOn (iterD d J fun z => L (f z)) (fun z => L (iterD d J f z)) Ω := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro x hx
    have h1 := ((contDiffOn_iterD hΩ hf d J).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    have h2 : HasFDerivAt (fun z => L (iterD d J f z)) (L.comp (fderiv ℝ (iterD d J f) x)) x :=
      L.hasFDerivAt.comp x h1.hasFDerivAt
    simp only [iterD_cons]
    rw [(ih.eventuallyEq_of_mem (hΩ.mem_nhds hx)).fderiv_eq, h2.fderiv]
    rfl

end Linear

/-- The slices of the derivatives of a function smooth on the open slab are continuous. -/
theorem continuous_slice_iterD {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f (slab T))
    (J : List (Option (Fin 2))) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Continuous fun x : Plane => iterD etx J f (t, x) :=
  (contDiff_slice (contDiffOn_iterD (isOpen_slab_path T) hf etx J) ht).continuous

/-! ### Stability of `C^∞([0, T]; H^∞)` -/

/-- `C^∞([0, T]; H^∞)` is stable under sums. -/
theorem HinfPath.add {f g : HPlane → F} (hf : HinfPath T f) (hg : HinfPath T g) :
    HinfPath T fun z => f z + g z := by
  have hf' := hf.1.mono (slab_subset_closed T)
  have hg' := hg.1.mono (slab_subset_closed T)
  refine ⟨hf.1.add hg.1, fun J => ?_⟩
  obtain ⟨M, hM, hfM⟩ := hf.2 J
  obtain ⟨N, hN, hgN⟩ := hg.2 J
  refine ⟨M + N, ENNReal.add_ne_top.2 ⟨hM, hN⟩, fun t ht => ?_⟩
  have heq : (fun x : Plane => iterD etx J (fun z => f z + g z) (t, x)) =
      (fun x => iterD etx J f (t, x)) + fun x => iterD etx J g (t, x) := by
    funext x
    exact iterD_add_eqOn (isOpen_slab_path T) hf' hg' J ⟨ht, mem_univ x⟩
  rw [heq]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add (hfM t ht) (hgN t ht))

/-- `C^∞([0, T]; H^∞)` is stable under continuous linear maps. -/
theorem HinfPath.clm {f : HPlane → F} (hf : HinfPath T f) (L : F →L[ℝ] G) :
    HinfPath T fun z => L (f z) := by
  have hf' := hf.1.mono (slab_subset_closed T)
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun J => ?_⟩
  obtain ⟨M, hM, hfM⟩ := hf.2 J
  refine ⟨‖L‖ₑ * M, ENNReal.mul_ne_top (by simp) hM, fun t ht => ?_⟩
  have heq : (fun x : Plane => iterD etx J (fun z => L (f z)) (t, x)) =
      fun x => L (iterD etx J f (t, x)) := by
    funext x
    exact iterD_clm_eqOn (isOpen_slab_path T) hf' L J ⟨ht, mem_univ x⟩
  rw [heq]
  refine le_trans ?_ (mul_le_mul_right (hfM t ht) ‖L‖ₑ)
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
    (L.continuous.comp (continuous_slice_iterD hf' J ht)).aestronglyMeasurable
    (Eventually.of_forall fun x => L.le_opENorm _)

/-- `C^∞([0, T]; H^∞)` is stable under differences. -/
theorem HinfPath.sub {f g : HPlane → F} (hf : HinfPath T f) (hg : HinfPath T g) :
    HinfPath T fun z => f z - g z := by
  have h := hf.add (hg.clm (-ContinuousLinearMap.id ℝ F))
  simpa [sub_eq_add_neg] using h

/-- A path on `[0, T]` is a path on every shorter interval. -/
theorem HinfPath.mono {f : HPlane → F} (hf : HinfPath T f) {T' : ℝ} (h : T' ≤ T) :
    HinfPath T' f := by
  refine ⟨hf.1.mono (prod_mono (Icc_subset_Icc_right h) Subset.rfl), fun J => ?_⟩
  obtain ⟨M, hM, hfM⟩ := hf.2 J
  exact ⟨M, hM, fun t ht => hfM t (Ioo_subset_Ioo_right h ht)⟩

/-- Only the values on the closed slab matter. -/
theorem HinfPath.congr {f g : HPlane → F} (hf : HinfPath T f)
    (h : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane), g z = f z) : HinfPath T g := by
  refine ⟨hf.1.congr h, fun J => ?_⟩
  obtain ⟨M, hM, hfM⟩ := hf.2 J
  refine ⟨M, hM, fun t ht => ?_⟩
  have heq : (fun x : Plane => iterD etx J g (t, x)) = fun x => iterD etx J f (t, x) := by
    funext x
    exact iterD_congr (isOpen_slab_path T) (fun z hz => h z (slab_subset_closed T hz)) J
      ⟨ht, mem_univ x⟩
  rw [heq]
  exact hfM t ht

/-- `C^∞([0, T]; H^∞)` is stable under `dSlab`. -/
theorem HinfPath.dSlab (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) (i : Option (Fin 2)) :
    HinfPath T (Magnetic.dSlab T i f) := by
  refine ⟨contDiffOn_dSlab hT hf.1 i, fun J => ?_⟩
  obtain ⟨M, hM, hfM⟩ := hf.2 (J ++ [i])
  refine ⟨M, hM, fun t ht => ?_⟩
  have heq : (fun x : Plane => iterD etx J (Magnetic.dSlab T i f) (t, x)) =
      fun x => iterD etx (J ++ [i]) f (t, x) := by
    funext x
    exact iterD_dSlab_eqOn i f J ⟨ht, mem_univ x⟩
  rw [heq]
  exact hfM t ht

/-- `C^∞([0, T]; H^∞)` is stable under spatial derivatives. -/
theorem HinfPath.sderiv (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) (j : Fin 2) :
    HinfPath T (Magnetic.sderiv j f) :=
  (hf.dSlab hT (some j)).congr (sderiv_eqOn_closed hf.1 j)

/-- `C^∞([0, T]; H^∞)` is stable under the time derivative. -/
theorem HinfPath.tderiv (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) :
    HinfPath T (Magnetic.tderiv T f) :=
  (hf.dSlab hT none).congr (tderiv_eqOn_closed hT hf.1)

end Magnetic
