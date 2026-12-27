module

public import css_gwp.Paradifferential.Box.Defs
public import css_gwp.Picard.Path.Basic
public import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Calculus on the box `[0, S] × [0, T] × ℝ²`

The classes `HinfBox` and `CbBox` are stable under sums, linear maps, the derivatives `dBox` and
bilinear maps; functions of `(t, x)` give functions on the box which do not depend on `s`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {T S : ℝ}

/-! ### The box -/

/-- The open box is contained in the closed box. -/
theorem dbox_subset_closed (T S : ℝ) : dbox T S ⊆ dboxClosed T S :=
  prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Subset.rfl)

/-- The open box is open. -/
theorem isOpen_dbox (T S : ℝ) : IsOpen (dbox T S) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)

/-- The closed box has unique derivatives. -/
theorem uniqueDiffOn_dboxClosed (hT : 0 < T) (hS : 0 < S) : UniqueDiffOn ℝ (dboxClosed T S) :=
  (uniqueDiffOn_Icc hS).prod ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)

/-- The closed box is a neighbourhood of the points of the open box. -/
theorem dboxClosed_mem_nhds {z : DSpace} (hz : z ∈ dbox T S) : dboxClosed T S ∈ 𝓝 z :=
  mem_of_superset ((isOpen_dbox T S).mem_nhds hz) (dbox_subset_closed T S)

/-- On the open box `dBox` is the usual derivative. -/
theorem dBox_eq {f : DSpace → F} (i : Option (Option (Fin 2))) {z : DSpace} (hz : z ∈ dbox T S) :
    dBox T S i f z = fderiv ℝ f z (dstx i) := by
  rw [dBox, fderivWithin_of_mem_nhds (dboxClosed_mem_nhds hz)]

/-- `dBox` preserves smoothness on the closed box. -/
theorem contDiffOn_dBox (hT : 0 < T) (hS : 0 < S) {f : DSpace → F}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (i : Option (Option (Fin 2))) :
    ContDiffOn ℝ ∞ (dBox T S i f) (dboxClosed T S) :=
  (hf.fderivWithin (uniqueDiffOn_dboxClosed hT hS) (by simp)).clm_apply contDiffOn_const

/-- On the open box `dBox` is `iterD` with one letter. -/
theorem dBox_eqOn (i : Option (Option (Fin 2))) (f : DSpace → F) :
    EqOn (dBox T S i f) (iterD dstx [i] f) (dbox T S) := fun z hz => by
  rw [dBox_eq i hz]
  rfl

/-- Derivatives of `dBox T S i f` on the open box are derivatives of `f`. -/
theorem iterD_dBox_eqOn (i : Option (Option (Fin 2))) (f : DSpace → F)
    (J : List (Option (Option (Fin 2)))) :
    EqOn (iterD dstx J (dBox T S i f)) (iterD dstx (J ++ [i]) f) (dbox T S) := by
  rw [iterD_append]
  exact iterD_congr (isOpen_dbox T S) (dBox_eqOn i f) J

/-- The iterated derivative on the closed box, one-sided at the boundary. -/
@[expose] noncomputable def dWord (T S : ℝ) :
    List (Option (Option (Fin 2))) → (DSpace → F) → DSpace → F
  | [], f => f
  | i :: J, f => dBox T S i (dWord T S J f)

/-- On the open box `dWord` is `iterD`. -/
theorem dWord_eqOn (f : DSpace → F) (J : List (Option (Option (Fin 2)))) :
    EqOn (dWord T S J f) (iterD dstx J f) (dbox T S) := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons i J ih =>
    intro z hz
    change dBox T S i (dWord T S J f) z = fderiv ℝ (iterD dstx J f) z (dstx i)
    rw [dBox_eq i hz, (ih.eventuallyEq_of_mem ((isOpen_dbox T S).mem_nhds hz)).fderiv_eq]

/-- The slices in `x` of the derivatives of a function smooth on the open box are continuous. -/
theorem continuous_slice_iterD_dbox {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dbox T S))
    (J : List (Option (Option (Fin 2)))) {s t : ℝ} (hs : s ∈ Ioo 0 S) (ht : t ∈ Ioo 0 T) :
    Continuous fun x : Plane => iterD dstx J f (s, (t, x)) :=
  (contDiffOn_iterD (isOpen_dbox T S) hf dstx J).continuousOn.comp_continuous
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    fun x => ⟨hs, ht, mem_univ x⟩

/-! ### Sums, linear maps, derivatives -/

/-- Only the values on the closed box matter. -/
theorem HinfBox.congr {f g : DSpace → F} (hf : HinfBox T S f) (h : EqOn g f (dboxClosed T S)) :
    HinfBox T S g := by
  refine ⟨hf.1.congr h, fun J => ?_⟩
  obtain ⟨M, hM, hfM⟩ := hf.2 J
  refine ⟨M, hM, fun s hs t ht => ?_⟩
  have heq : (fun x : Plane => iterD dstx J g (s, (t, x))) =
      fun x => iterD dstx J f (s, (t, x)) := by
    funext x
    exact iterD_congr (isOpen_dbox T S) (h.mono (dbox_subset_closed T S)) J
      ⟨hs, ht, mem_univ x⟩
  rw [heq]
  exact hfM s hs t ht

/-- Only the values on the closed box matter. -/
theorem CbBox.congr {f g : DSpace → F} (hf : CbBox T S f) (h : EqOn g f (dboxClosed T S)) :
    CbBox T S g := by
  refine ⟨hf.1.congr h, fun J => ?_⟩
  obtain ⟨M, hM⟩ := hf.2 J
  refine ⟨M, fun z hz => ?_⟩
  rw [iterD_congr (isOpen_dbox T S) (h.mono (dbox_subset_closed T S)) J hz]
  exact hM z hz

/-- `C^∞([0, S] × [0, T]; H^∞)` is stable under sums. -/
theorem HinfBox.add {f g : DSpace → F} (hf : HinfBox T S f) (hg : HinfBox T S g) :
    HinfBox T S fun z => f z + g z := by
  have hf' := hf.1.mono (dbox_subset_closed T S)
  have hg' := hg.1.mono (dbox_subset_closed T S)
  refine ⟨hf.1.add hg.1, fun J => ?_⟩
  obtain ⟨M, hM, hfM⟩ := hf.2 J
  obtain ⟨N, hN, hgN⟩ := hg.2 J
  refine ⟨M + N, ENNReal.add_ne_top.2 ⟨hM, hN⟩, fun s hs t ht => ?_⟩
  have heq : (fun x : Plane => iterD dstx J (fun z => f z + g z) (s, (t, x))) =
      (fun x => iterD dstx J f (s, (t, x))) + fun x => iterD dstx J g (s, (t, x)) := by
    funext x
    exact iterD_add_eqOn (isOpen_dbox T S) hf' hg' J ⟨hs, ht, mem_univ x⟩
  rw [heq]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add (hfM s hs t ht) (hgN s hs t ht))

/-- `C^∞([0, S] × [0, T]; H^∞)` is stable under continuous linear maps. -/
theorem HinfBox.clm {f : DSpace → F} (hf : HinfBox T S f) (L : F →L[ℝ] G) :
    HinfBox T S fun z => L (f z) := by
  have hf' := hf.1.mono (dbox_subset_closed T S)
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun J => ?_⟩
  obtain ⟨M, hM, hfM⟩ := hf.2 J
  refine ⟨‖L‖ₑ * M, ENNReal.mul_ne_top (by simp) hM, fun s hs t ht => ?_⟩
  have heq : (fun x : Plane => iterD dstx J (fun z => L (f z)) (s, (t, x))) =
      fun x => L (iterD dstx J f (s, (t, x))) := by
    funext x
    exact iterD_clm_eqOn (isOpen_dbox T S) hf' L J ⟨hs, ht, mem_univ x⟩
  rw [heq]
  refine le_trans ?_ (mul_le_mul_right (hfM s hs t ht) ‖L‖ₑ)
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
    (L.continuous.comp (continuous_slice_iterD_dbox hf' J hs ht)).aestronglyMeasurable
    (Eventually.of_forall fun x => L.le_opENorm _)

/-- `C^∞([0, S] × [0, T]; H^∞)` is stable under differences. -/
theorem HinfBox.sub {f g : DSpace → F} (hf : HinfBox T S f) (hg : HinfBox T S g) :
    HinfBox T S fun z => f z - g z := by
  have h := hf.add (hg.clm (-ContinuousLinearMap.id ℝ F))
  simpa [sub_eq_add_neg] using h

/-- `C_b^∞` is stable under sums. -/
theorem CbBox.add {f g : DSpace → F} (hf : CbBox T S f) (hg : CbBox T S g) :
    CbBox T S fun z => f z + g z := by
  refine ⟨hf.1.add hg.1, fun J => ?_⟩
  obtain ⟨M, hM⟩ := hf.2 J
  obtain ⟨N, hN⟩ := hg.2 J
  refine ⟨M + N, fun z hz => ?_⟩
  rw [iterD_add_eqOn (isOpen_dbox T S) (hf.1.mono (dbox_subset_closed T S))
    (hg.1.mono (dbox_subset_closed T S)) J hz]
  exact (norm_add_le _ _).trans (add_le_add (hM z hz) (hN z hz))

/-- `C_b^∞` is stable under continuous linear maps. -/
theorem CbBox.clm {f : DSpace → F} (hf : CbBox T S f) (L : F →L[ℝ] G) :
    CbBox T S fun z => L (f z) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun J => ?_⟩
  obtain ⟨M, hM⟩ := hf.2 J
  refine ⟨‖L‖ * M, fun z hz => ?_⟩
  rw [iterD_clm_eqOn (isOpen_dbox T S) (hf.1.mono (dbox_subset_closed T S)) L J hz]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg L))

/-- `C_b^∞` is stable under differences. -/
theorem CbBox.sub {f g : DSpace → F} (hf : CbBox T S f) (hg : CbBox T S g) :
    CbBox T S fun z => f z - g z := by
  have h := hf.add (hg.clm (-ContinuousLinearMap.id ℝ F))
  simpa [sub_eq_add_neg] using h

/-- `C^∞([0, S] × [0, T]; H^∞)` is stable under `dBox`. -/
theorem HinfBox.dBox (hT : 0 < T) (hS : 0 < S) {f : DSpace → F} (hf : HinfBox T S f)
    (i : Option (Option (Fin 2))) : HinfBox T S (dBox T S i f) := by
  refine ⟨contDiffOn_dBox hT hS hf.1 i, fun J => ?_⟩
  obtain ⟨M, hM, hfM⟩ := hf.2 (J ++ [i])
  refine ⟨M, hM, fun s hs t ht => ?_⟩
  have heq : (fun x : Plane => iterD dstx J (Magnetic.dBox T S i f) (s, (t, x))) =
      fun x => iterD dstx (J ++ [i]) f (s, (t, x)) := by
    funext x
    exact iterD_dBox_eqOn i f J ⟨hs, ht, mem_univ x⟩
  rw [heq]
  exact hfM s hs t ht

/-- `C_b^∞` is stable under `dBox`. -/
theorem CbBox.dBox (hT : 0 < T) (hS : 0 < S) {f : DSpace → F} (hf : CbBox T S f)
    (i : Option (Option (Fin 2))) : CbBox T S (dBox T S i f) := by
  refine ⟨contDiffOn_dBox hT hS hf.1 i, fun J => ?_⟩
  obtain ⟨M, hM⟩ := hf.2 (J ++ [i])
  refine ⟨M, fun z hz => ?_⟩
  rw [iterD_dBox_eqOn i f J hz]
  exact hM z hz

/-- `C^∞([0, S] × [0, T]; H^∞)` is stable under `dWord`. -/
theorem HinfBox.dWord (hT : 0 < T) (hS : 0 < S) {f : DSpace → F} (hf : HinfBox T S f)
    (J : List (Option (Option (Fin 2)))) : HinfBox T S (dWord T S J f) := by
  induction J with
  | nil => exact hf
  | cons i J ih => exact ih.dBox hT hS i

/-- `C_b^∞` is stable under `dWord`. -/
theorem CbBox.dWord (hT : 0 < T) (hS : 0 < S) {f : DSpace → F} (hf : CbBox T S f)
    (J : List (Option (Option (Fin 2)))) : CbBox T S (dWord T S J f) := by
  induction J with
  | nil => exact hf
  | cons i J ih => exact ih.dBox hT hS i

/-! ### Bilinear maps -/

/-- Leibniz rule for a bilinear map, on the open box. -/
theorem iterD_bilin_concat_dbox (B : F →L[ℝ] G →L[ℝ] H) {f : DSpace → F}
    {g : DSpace → G} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (hg : ContDiffOn ℝ ∞ g (dboxClosed T S)) (J : List (Option (Option (Fin 2))))
    (i : Option (Option (Fin 2))) :
    EqOn (iterD dstx (J ++ [i]) fun z => B (f z) (g z))
      (iterD dstx J fun z => B (dBox T S i f z) (g z) + B (f z) (dBox T S i g z))
      (dbox T S) := by
  rw [iterD_append]
  refine iterD_congr (isOpen_dbox T S) (fun z hz => ?_) J
  have h1 : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
  have h3 : HasFDerivAt (fun z => B (f z) (g z))
      (B.precompR DSpace (f z) (fderiv ℝ g z) + B.precompL DSpace (fderiv ℝ f z) (g z)) z :=
    B.hasFDerivAt_of_bilinear h1.hasFDerivAt h2.hasFDerivAt
  rw [dBox_eq i hz, dBox_eq i hz]
  simp only [iterD_cons, iterD_nil, h3.fderiv]
  simp [add_comm]

/-- `C_b^∞` is stable under bilinear maps. -/
theorem CbBox.bilin (B : F →L[ℝ] G →L[ℝ] H) {f : DSpace → F} {g : DSpace → G} (hT : 0 < T)
    (hS : 0 < S) (hf : CbBox T S f) (hg : CbBox T S g) : CbBox T S fun z => B (f z) (g z) := by
  refine ⟨(B.contDiff.comp_contDiffOn hf.1).clm_apply hg.1, fun J => ?_⟩
  induction J using List.reverseRecOn generalizing f g with
  | nil =>
    obtain ⟨M, hM⟩ := hf.2 []
    obtain ⟨N, hN⟩ := hg.2 []
    refine ⟨‖B‖ * M * N, fun z hz => ?_⟩
    have h1 : ‖f z‖ ≤ M := hM z hz
    refine (B.le_opNorm₂ (f z) (g z)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg B)) (hN z hz) (norm_nonneg _)
      (mul_nonneg (norm_nonneg B) ((norm_nonneg _).trans h1))
  | append_singleton J i ih =>
    have hf' := hf.dBox hT hS i
    have hg' := hg.dBox hT hS i
    obtain ⟨M, hM⟩ := ih hf' hg
    obtain ⟨N, hN⟩ := ih hf hg'
    refine ⟨M + N, fun z hz => ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun z => B (Magnetic.dBox T S i f z) (g z)) (dbox T S) :=
      ((B.contDiff.comp_contDiffOn hf'.1).clm_apply hg.1).mono (dbox_subset_closed T S)
    have h2 : ContDiffOn ℝ ∞ (fun z => B (f z) (Magnetic.dBox T S i g z)) (dbox T S) :=
      ((B.contDiff.comp_contDiffOn hf.1).clm_apply hg'.1).mono (dbox_subset_closed T S)
    rw [iterD_bilin_concat_dbox B hf.1 hg.1 J i hz,
      iterD_add_eqOn (isOpen_dbox T S) h1 h2 J hz]
    exact (norm_add_le _ _).trans (add_le_add (hM z hz) (hN z hz))

/-- `C_b^∞` multiplies `C^∞([0, S] × [0, T]; H^∞)` into itself. -/
theorem CbBox.bilin_hinf (B : F →L[ℝ] G →L[ℝ] H) {f : DSpace → F} {g : DSpace → G} (hT : 0 < T)
    (hS : 0 < S) (hf : CbBox T S f) (hg : HinfBox T S g) :
    HinfBox T S fun z => B (f z) (g z) := by
  refine ⟨(B.contDiff.comp_contDiffOn hf.1).clm_apply hg.1, fun J => ?_⟩
  induction J using List.reverseRecOn generalizing f g with
  | nil =>
    obtain ⟨M, hM⟩ := hf.2 []
    obtain ⟨N, hN, hgN⟩ := hg.2 []
    refine ⟨ENNReal.ofReal (‖B‖ * M) * N, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN,
      fun s hs t ht => ?_⟩
    refine le_trans ?_ (mul_le_mul_right (hgN s hs t ht) _)
    have hc : Continuous fun x : Plane => B (f (s, (t, x))) (g (s, (t, x))) :=
      (B.continuous.comp (continuous_slice_iterD_dbox (hf.1.mono (dbox_subset_closed T S)) []
        hs ht)).clm_apply
        (continuous_slice_iterD_dbox (hg.1.mono (dbox_subset_closed T S)) [] hs ht)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_) 2
    have h1 : ‖f (s, (t, x))‖ ≤ M := hM (s, (t, x)) ⟨hs, ht, mem_univ x⟩
    exact (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg B)) (norm_nonneg _))
  | append_singleton J i ih =>
    have hf' := hf.dBox hT hS i
    have hg' := hg.dBox hT hS i
    obtain ⟨M, hM, hMb⟩ := ih hf' hg
    obtain ⟨N, hN, hNb⟩ := ih hf hg'
    refine ⟨M + N, ENNReal.add_ne_top.2 ⟨hM, hN⟩, fun s hs t ht => ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun z => B (Magnetic.dBox T S i f z) (g z)) (dbox T S) :=
      ((B.contDiff.comp_contDiffOn hf'.1).clm_apply hg.1).mono (dbox_subset_closed T S)
    have h2 : ContDiffOn ℝ ∞ (fun z => B (f z) (Magnetic.dBox T S i g z)) (dbox T S) :=
      ((B.contDiff.comp_contDiffOn hf.1).clm_apply hg'.1).mono (dbox_subset_closed T S)
    have heq : (fun x : Plane => iterD dstx (J ++ [i]) (fun z => B (f z) (g z)) (s, (t, x))) =
        (fun x => iterD dstx J (fun z => B (Magnetic.dBox T S i f z) (g z)) (s, (t, x))) +
          fun x => iterD dstx J (fun z => B (f z) (Magnetic.dBox T S i g z)) (s, (t, x)) := by
      funext x
      have hz : (s, (t, x)) ∈ dbox T S := ⟨hs, ht, mem_univ x⟩
      rw [iterD_bilin_concat_dbox B hf.1 hg.1 J i hz,
        iterD_add_eqOn (isOpen_dbox T S) h1 h2 J hz]
      rfl
    rw [heq]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (hMb s hs t ht) (hNb s hs t ht))

/-! ### Functions of `(t, x)` -/

/-- Derivatives of a function of `(t, x)` are zero or derivatives in `(t, x)`. -/
theorem iterD_dstx_snd {g : HPlane → F} (hg : ContDiffOn ℝ ∞ g (slab T))
    (J : List (Option (Option (Fin 2)))) :
    EqOn (iterD dstx J fun z : DSpace => g z.2) 0 (dbox T S) ∨
      ∃ K : List (Option (Fin 2)),
        EqOn (iterD dstx J fun z : DSpace => g z.2) (fun z => iterD etx K g z.2) (dbox T S) := by
  induction J with
  | nil => exact Or.inr ⟨[], fun _ _ => rfl⟩
  | cons i J ih =>
    have hO := isOpen_dbox T S
    rcases ih with h | ⟨K, h⟩
    · refine Or.inl fun z hz => ?_
      rw [iterD_cons]
      change fderiv ℝ _ z (dstx i) = 0
      rw [(h.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq]
      simp
    · have hK := contDiffOn_iterD (isOpen_slab_path T) hg etx K
      have hd : ∀ z ∈ dbox T S, iterD dstx (i :: J) (fun z : DSpace => g z.2) z =
          fderiv ℝ (iterD etx K g) z.2 (dstx i).2 := by
        intro z hz
        have h' : HasFDerivAt (fun w : DSpace => iterD etx K g w.2)
            ((fderiv ℝ (iterD etx K g) z.2).comp (ContinuousLinearMap.snd ℝ ℝ HPlane)) z :=
          ((hK.contDiffAt ((isOpen_slab_path T).mem_nhds hz.2)).differentiableAt
            (by simp)).hasFDerivAt.comp z hasFDerivAt_snd
        change fderiv ℝ _ z (dstx i) = _
        rw [(h.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq, h'.fderiv]
        rfl
      cases i with
      | none =>
        refine Or.inl fun z hz => (hd z hz).trans ?_
        exact map_zero (fderiv ℝ (iterD etx K g) z.2)
      | some μ =>
        refine Or.inr ⟨μ :: K, fun z hz => (hd z hz).trans ?_⟩
        cases μ <;> rfl

/-- A function of `(t, x)` in `C^∞([0, T]; H^∞)`, as a function on the box. -/
theorem HinfPath.box {g : HPlane → F} (hg : HinfPath T g) (S : ℝ) :
    HinfBox T S fun z => g z.2 := by
  refine ⟨hg.1.comp contDiff_snd.contDiffOn fun z hz => hz.2, fun J => ?_⟩
  rcases iterD_dstx_snd (S := S) (hg.1.mono (slab_subset_closed T)) J with h0 | ⟨K, hK⟩
  · refine ⟨0, ENNReal.zero_ne_top, fun s hs t ht => ?_⟩
    have heq : (fun x : Plane => iterD dstx J (fun z : DSpace => g z.2) (s, (t, x))) = 0 := by
      funext x
      exact h0 ⟨hs, ht, mem_univ x⟩
    rw [heq]
    exact le_of_eq eLpNorm_zero
  · obtain ⟨M, hM, hgM⟩ := hg.2 K
    refine ⟨M, hM, fun s hs t ht => ?_⟩
    have heq : (fun x : Plane => iterD dstx J (fun z : DSpace => g z.2) (s, (t, x))) =
        fun x => iterD etx K g (t, x) := by
      funext x
      exact hK ⟨hs, ht, mem_univ x⟩
    rw [heq]
    exact hgM t ht

/-- A function of `(t, x)` in `C_b^∞`, as a function on the box. -/
theorem CbPath.box {g : HPlane → F} (hg : CbPath T g) (S : ℝ) : CbBox T S fun z => g z.2 := by
  refine ⟨hg.1.comp contDiff_snd.contDiffOn fun z hz => hz.2, fun J => ?_⟩
  rcases iterD_dstx_snd (S := S) (hg.1.mono (slab_subset_closed T)) J with h0 | ⟨K, hK⟩
  · refine ⟨0, fun z hz => ?_⟩
    rw [h0 hz]
    simp
  · obtain ⟨M, hM⟩ := hg.2 K
    refine ⟨M, fun z hz => ?_⟩
    rw [hK hz]
    exact hM z.2 hz.2

end Magnetic
