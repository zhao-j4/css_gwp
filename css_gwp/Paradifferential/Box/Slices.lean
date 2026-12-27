module

public import css_gwp.Paradifferential.Box.Basic
public import css_gwp.Picard.Path.Slices
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Slices of functions on the box

For fixed `t`, a function in `C^∞([0, S] × [0, T]; H^∞)` is a path in heat-time; for fixed `s` it
is a path in time; its space slices are in `H^∞`, uniformly in `(s, t)`, up to the boundary.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T S : ℝ}

/-! ### Affine maps from a slab into the box -/

/-- The chain rule for the restriction of `g` to the image of an affine map `w ↦ c + ι w`, at
points where the image lies in the closed box. -/
private theorem hasFDerivAt_comp_affine {T' : ℝ} (hT' : 0 < T') {g : DSpace → F}
    (hg : ContDiffOn ℝ ∞ g (dboxClosed T S)) (c : DSpace) (ι : HPlane →L[ℝ] DSpace)
    (hmaps : MapsTo (fun w => c + ι w) (Icc 0 T' ×ˢ univ) (dboxClosed T S)) {w : HPlane}
    (hw : w ∈ slab T') :
    HasFDerivAt (fun w => g (c + ι w))
      ((fderivWithin ℝ g (dboxClosed T S) (c + ι w)).comp ι) w := by
  have hw' : w ∈ Icc 0 T' ×ˢ (univ : Set Plane) := slab_subset_closed T' hw
  have h1 : HasFDerivWithinAt g (fderivWithin ℝ g (dboxClosed T S) (c + ι w)) (dboxClosed T S)
      (c + ι w) :=
    (hg.differentiableOn (by simp) _ (hmaps hw')).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun w => c + ι w) ι w := ι.hasFDerivAt.const_add c
  have := hT'
  exact (h1.comp w h2.hasFDerivWithinAt hmaps).hasFDerivAt (closedSlab_mem_nhds hw)

/-- The derivatives of a slice are the slices of the derivatives. -/
private theorem iterD_comp_affine {T' : ℝ} (hT : 0 < T) (hS : 0 < S) (hT' : 0 < T')
    {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (c : DSpace)
    (ι : HPlane →L[ℝ] DSpace) (φ : Option (Fin 2) → Option (Option (Fin 2)))
    (hι : ∀ i, ι (etx i) = dstx (φ i))
    (hmaps : MapsTo (fun w => c + ι w) (Icc 0 T' ×ˢ univ) (dboxClosed T S))
    (J : List (Option (Fin 2))) :
    EqOn (iterD etx J fun w => f (c + ι w)) (fun w => dWord T S (J.map φ) f (c + ι w))
      (slab T') := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons i J ih =>
    intro w hw
    have hg : ContDiffOn ℝ ∞ (dWord T S (J.map φ) f) (dboxClosed T S) := by
      induction J.map φ with
      | nil => exact hf
      | cons a l ihl => exact contDiffOn_dBox hT hS ihl a
    change fderiv ℝ (iterD etx J fun w => f (c + ι w)) w (etx i) = _
    rw [(ih.eventuallyEq_of_mem ((isOpen_slab_path T').mem_nhds hw)).fderiv_eq,
      (hasFDerivAt_comp_affine hT' hg c ι hmaps hw).fderiv]
    change fderivWithin ℝ (dWord T S (J.map φ) f) (dboxClosed T S) (c + ι w) (ι (etx i)) =
      dBox T S (φ i) (dWord T S (J.map φ) f) (c + ι w)
    rw [hι]
    rfl

/-! ### Space slices -/

/-- The space slices of a function smooth on the closed box are smooth. -/
theorem contDiff_slice_box {n : WithTop ℕ∞} {f : DSpace → F}
    (hf : ContDiffOn ℝ n f (dboxClosed T S)) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ n fun x : Plane => f (s, (t, x)) :=
  contDiffOn_univ.1 (hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
    fun x _ => ⟨hs, ht, mem_univ x⟩)

/-- The word in the directions of the box of a word in the space directions. -/
private abbrev spWord (J : List (Fin 2)) : List (Option (Option (Fin 2))) :=
  J.map fun j => some (some j)

/-- The derivatives of a space slice, up to the boundary. -/
private theorem iterD_slice_box (hT : 0 < T) (hS : 0 < S) {f : DSpace → F} (hf : HinfBox T S f)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (J : List (Fin 2)) :
    (iterD e J fun x : Plane => f (s, (t, x))) =
      fun x => dWord T S (spWord J) f (s, (t, x)) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    rw [iterD_cons, ih]
    have hg := (hf.dWord hT hS (spWord J)).1
    have h1 : HasFDerivWithinAt (dWord T S (spWord J) f)
        (fderivWithin ℝ (dWord T S (spWord J) f) (dboxClosed T S) (s, (t, x)))
        (dboxClosed T S) (s, (t, x)) :=
      (hg.differentiableOn (by simp) _ ⟨hs, ht, mem_univ x⟩).hasFDerivWithinAt
    have h2 : HasFDerivAt (fun y : Plane => dWord T S (spWord J) f (s, (t, y)))
        ((fderivWithin ℝ (dWord T S (spWord J) f) (dboxClosed T S) (s, (t, x))).comp
          ((ContinuousLinearMap.inr ℝ ℝ HPlane).comp (ContinuousLinearMap.inr ℝ ℝ Plane))) x := by
      rw [← hasFDerivWithinAt_univ]
      exact h1.comp x ((hasFDerivAt_prodMk_right s (t, x)).comp x
        (hasFDerivAt_prodMk_right t x)).hasFDerivWithinAt
        (show MapsTo (fun y : Plane => ((s, (t, y)) : DSpace)) univ (dboxClosed T S) from
          fun y _ => ⟨hs, ht, mem_univ y⟩)
    change fderiv ℝ (fun y : Plane => dWord T S (spWord J) f (s, (t, y))) x (e j) = _
    rw [h2.fderiv]
    rfl

/-- The `L²` bound holds up to the boundary of the box. -/
private theorem exists_slice_bound_box (hT : 0 < T) (hS : 0 < S) {f : DSpace → F}
    (hf : HinfBox T S f) : ∃ M : ℝ≥0, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => f (s, (t, x))) 2 volume ≤ M := by
  obtain ⟨M, hM, hfM⟩ := hf.2 []
  refine ⟨M.toNNReal, fun s hs t ht => ?_⟩
  rw [ENNReal.coe_toNNReal hM]
  have hs' : s ∈ closure (Ioo 0 S) := by rwa [closure_Ioo hS.ne]
  have ht' : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.1 hs'
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.1 ht'
  have hmem : ∀ n, u n ∈ Icc 0 S ∧ v n ∈ Icc 0 T := fun n =>
    ⟨Ioo_subset_Icc_self (hu n), Ioo_subset_Icc_self (hv n)⟩
  have hptw : ∀ x : Plane,
      Tendsto (fun n => f (u n, (v n, x))) atTop (𝓝 (f (s, (t, x)))) := by
    intro x
    have h1 : ContinuousWithinAt f (dboxClosed T S) (s, (t, x)) :=
      hf.1.continuousOn _ ⟨hs, ht, mem_univ x⟩
    exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hulim.prodMk_nhds (hvlim.prodMk_nhds tendsto_const_nhds),
        Eventually.of_forall fun n => ⟨(hmem n).1, (hmem n).2, mem_univ x⟩⟩)
  refine le_trans (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2)
    (f := fun n x => f (u n, (v n, x)))
    (fun n => (contDiff_slice_box hf.1 (hmem n).1 (hmem n).2).continuous.aestronglyMeasurable)
    (fun x => f (s, (t, x))) (contDiff_slice_box hf.1 hs ht).continuous.aestronglyMeasurable
    (Eventually.of_forall hptw)) ?_
  exact liminf_le_of_frequently_le'
    (Frequently.of_forall fun n => hfM (u n) (hu n) (v n) (hv n))

/-- The space slices are in `H^∞`, with bounds uniform in `(s, t)`, up to the boundary. -/
theorem HinfBox.slice (hT : 0 < T) (hS : 0 < S) {f : DSpace → F} (hf : HinfBox T S f) :
    (∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, Hinf fun x : Plane => f (s, (t, x))) ∧
      ∀ J : List (Fin 2), ∃ M : ℝ≥0, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
        eLpNorm (iterD e J fun x : Plane => f (s, (t, x))) 2 volume ≤ M := by
  have key : ∀ J : List (Fin 2), ∃ M : ℝ≥0, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      eLpNorm (iterD e J fun x : Plane => f (s, (t, x))) 2 volume ≤ M := by
    intro J
    obtain ⟨M, hM⟩ := exists_slice_bound_box hT hS (hf.dWord hT hS (spWord J))
    refine ⟨M, fun s hs t ht => ?_⟩
    rw [iterD_slice_box hT hS hf hs ht]
    exact hM s hs t ht
  refine ⟨fun s hs t ht => ⟨contDiff_slice_box hf.1 hs ht, fun J => ?_⟩, key⟩
  obtain ⟨M, hM⟩ := key J
  unfold MemLp
  rw [inhmgELpNorm_eq_eLpNorm one_le_two]
  exact (hM s hs t ht).trans_lt ENNReal.coe_lt_top

/-! ### Slices in one of the variables `t`, `s` -/

/-- A bounded smooth function is bounded with all `dWord`s on the closed box. -/
private theorem CbBox.exists_dWord_bound (hT : 0 < T) (hS : 0 < S) {f : DSpace → F}
    (hf : CbBox T S f) (K : List (Option (Option (Fin 2)))) :
    ∃ M : ℝ, ∀ z ∈ dboxClosed T S, ‖Magnetic.dWord T S K f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hf.dWord hT hS K).2 []
  refine ⟨M, fun z hz => ?_⟩
  have hcl : z ∈ closure (dbox T S) := by
    simpa only [dbox, slab, dboxClosed, closure_prod_eq, closure_Ioo hS.ne,
      closure_Ioo hT.ne, closure_univ] using hz
  have : (𝓝[dbox T S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine le_of_tendsto (((hf.dWord hT hS K).1.continuousOn z hz).mono
    (dbox_subset_closed T S)).norm ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using hM w hw

private theorem HinfBox.comp_affine {T' : ℝ} (hT : 0 < T) (hS : 0 < S) (hT' : 0 < T')
    {f : DSpace → F} (hf : HinfBox T S f) (c : DSpace) (ι : HPlane →L[ℝ] DSpace)
    (φ : Option (Fin 2) → Option (Option (Fin 2))) (hι : ∀ i, ι (etx i) = dstx (φ i))
    (hmaps : MapsTo (fun w => c + ι w) (Icc 0 T' ×ˢ univ) (dboxClosed T S))
    (hslice : ∀ r ∈ Ioo 0 T', ∃ s ∈ Icc 0 S, ∃ t ∈ Icc 0 T,
      ∀ x : Plane, c + ι (r, x) = (s, (t, x))) :
    HinfPath T' fun w => f (c + ι w) := by
  refine ⟨hf.1.comp (contDiff_const.add ι.contDiff).contDiffOn hmaps, fun J => ?_⟩
  obtain ⟨M, hM⟩ := exists_slice_bound_box hT hS (hf.dWord hT hS (J.map φ))
  refine ⟨M, ENNReal.coe_ne_top, fun r hr => ?_⟩
  obtain ⟨s, hs, t, ht, heq⟩ := hslice r hr
  have h : (fun x : Plane => iterD etx J (fun w => f (c + ι w)) (r, x)) =
      fun x => Magnetic.dWord T S (J.map φ) f (s, (t, x)) := by
    funext x
    rw [iterD_comp_affine hT hS hT' hf.1 c ι φ hι hmaps J ⟨hr, mem_univ x⟩, ← heq x]
  rw [h]
  exact hM s hs t ht

private theorem CbBox.comp_affine {T' : ℝ} (hT : 0 < T) (hS : 0 < S) (hT' : 0 < T')
    {f : DSpace → F} (hf : CbBox T S f) (c : DSpace) (ι : HPlane →L[ℝ] DSpace)
    (φ : Option (Fin 2) → Option (Option (Fin 2))) (hι : ∀ i, ι (etx i) = dstx (φ i))
    (hmaps : MapsTo (fun w => c + ι w) (Icc 0 T' ×ˢ univ) (dboxClosed T S)) :
    CbPath T' fun w => f (c + ι w) := by
  refine ⟨hf.1.comp (contDiff_const.add ι.contDiff).contDiffOn hmaps, fun J => ?_⟩
  obtain ⟨M, hM⟩ := hf.exists_dWord_bound hT hS (J.map φ)
  refine ⟨M, fun w hw => ?_⟩
  rw [iterD_comp_affine hT hS hT' hf.1 c ι φ hι hmaps J hw]
  exact hM _ (hmaps (slab_subset_closed T' hw))

/-- The linear map `(s, x) ↦ (s, (0, x))`. -/
private noncomputable def inS : HPlane →L[ℝ] DSpace :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).prod
    ((0 : HPlane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ Plane))

/-- The linear map `(t, x) ↦ (0, (t, x))`. -/
private noncomputable def inT : HPlane →L[ℝ] DSpace := ContinuousLinearMap.inr ℝ ℝ HPlane

private theorem inS_etx (i : Option (Fin 2)) :
    inS (etx i) = dstx (i.map fun j => some j) := by
  cases i <;> rfl

private theorem inT_etx (i : Option (Fin 2)) : inT (etx i) = dstx (some i) := by
  cases i <;> rfl

private theorem add_inS (t : ℝ) (w : HPlane) :
    ((0, (t, 0)) : DSpace) + inS w = (w.1, (t, w.2)) := by
  simp [inS]

private theorem add_inT (s : ℝ) (w : HPlane) : ((s, 0) : DSpace) + inT w = (s, w) := by
  simp [inT]

private theorem mapsTo_inS {t : ℝ} (ht : t ∈ Icc 0 T) :
    MapsTo (fun w => ((0, (t, 0)) : DSpace) + inS w) (Icc 0 S ×ˢ univ) (dboxClosed T S) :=
  fun w hw => by
    change _ + inS w ∈ _
    rw [add_inS]
    exact ⟨hw.1, ht, mem_univ _⟩

private theorem mapsTo_inT {s : ℝ} (hs : s ∈ Icc 0 S) :
    MapsTo (fun w => ((s, 0) : DSpace) + inT w) (Icc 0 T ×ˢ univ) (dboxClosed T S) :=
  fun w hw => by
    change _ + inT w ∈ _
    rw [add_inT]
    exact ⟨hs, hw.1, mem_univ _⟩

/-- For fixed `t`, a path in heat-time. -/
theorem HinfBox.slice_t (hT : 0 < T) (hS : 0 < S) {f : DSpace → F} (hf : HinfBox T S f) {t : ℝ}
    (ht : t ∈ Icc 0 T) : HinfPath S fun w => f (w.1, (t, w.2)) := by
  have h := hf.comp_affine hT hS hS (0, (t, 0)) inS _ inS_etx
    (mapsTo_inS ht) (fun r hr => ⟨r, Ioo_subset_Icc_self hr, t, ht, fun x => add_inS t (r, x)⟩)
  simpa only [add_inS] using h

/-- For fixed `t`, a bounded smooth path in heat-time. -/
theorem CbBox.slice_t (hT : 0 < T) (hS : 0 < S) {f : DSpace → F} (hf : CbBox T S f) {t : ℝ}
    (ht : t ∈ Icc 0 T) : CbPath S fun w => f (w.1, (t, w.2)) := by
  have h := hf.comp_affine hT hS hS (0, (t, 0)) inS _ inS_etx (mapsTo_inS ht)
  simpa only [add_inS] using h

/-- For fixed `s`, a path in time. -/
theorem HinfBox.slice_s (hT : 0 < T) (hS : 0 < S) {f : DSpace → F} (hf : HinfBox T S f) {s : ℝ}
    (hs : s ∈ Icc 0 S) : HinfPath T fun w => f (s, w) := by
  have h := hf.comp_affine hT hS hT (s, 0) inT _ inT_etx
    (mapsTo_inT hs) (fun r hr => ⟨s, hs, r, Ioo_subset_Icc_self hr, fun x => add_inT s (r, x)⟩)
  simpa only [add_inT] using h

/-- For fixed `s`, a bounded smooth path in time. -/
theorem CbBox.slice_s (hT : 0 < T) (hS : 0 < S) {f : DSpace → F} (hf : CbBox T S f) {s : ℝ}
    (hs : s ∈ Icc 0 S) : CbPath T fun w => f (s, w) := by
  have h := hf.comp_affine hT hS hT (s, 0) inT _ inT_etx (mapsTo_inT hs)
  simpa only [add_inT] using h

end Magnetic
