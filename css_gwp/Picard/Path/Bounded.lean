module

public import css_gwp.Picard.Path.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Bounded smooth paths

The class `C_b^∞([0, T] × ℝ²)` (`CbPath`) is stable under sums and bilinear maps, and it multiplies
`C^∞([0, T]; H^∞)` into itself. Functions of `x` alone give paths which are constant in time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ}

/-- `C_b^∞` is stable under sums. -/
theorem CbPath.add {f g : HPlane → F} (hf : CbPath T f) (hg : CbPath T g) :
    CbPath T fun z => f z + g z := by
  refine ⟨hf.1.add hg.1, fun J => ?_⟩
  obtain ⟨M, hM⟩ := hf.2 J
  obtain ⟨N, hN⟩ := hg.2 J
  refine ⟨M + N, fun z hz => ?_⟩
  rw [iterD_add_eqOn (isOpen_slab_path T) (hf.1.mono (slab_subset_closed T))
    (hg.1.mono (slab_subset_closed T)) J hz]
  exact (norm_add_le _ _).trans (add_le_add (hM z hz) (hN z hz))

/-- `C_b^∞` is stable under `dSlab`. -/
theorem CbPath.dSlab (hT : 0 < T) {f : HPlane → F} (hf : CbPath T f) (i : Option (Fin 2)) :
    CbPath T (Magnetic.dSlab T i f) := by
  refine ⟨contDiffOn_dSlab hT hf.1 i, fun J => ?_⟩
  obtain ⟨M, hM⟩ := hf.2 (J ++ [i])
  refine ⟨M, fun z hz => ?_⟩
  rw [iterD_dSlab_eqOn i f J hz]
  exact hM z hz

/-- Leibniz rule for a bilinear map, on the open slab. -/
theorem iterD_bilin_concat (B : F →L[ℝ] G →L[ℝ] H) {f : HPlane → F}
    {g : HPlane → G} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ g (Icc 0 T ×ˢ univ)) (J : List (Option (Fin 2))) (i : Option (Fin 2)) :
    EqOn (iterD etx (J ++ [i]) fun z => B (f z) (g z))
      (iterD etx J fun z => B (dSlab T i f z) (g z) + B (f z) (dSlab T i g z)) (slab T) := by
  rw [iterD_append]
  refine iterD_congr (isOpen_slab_path T) (fun z hz => ?_) J
  have h1 : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (closedSlab_mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (closedSlab_mem_nhds hz)).differentiableAt (by simp)
  have h3 : HasFDerivAt (fun z => B (f z) (g z))
      (B.precompR HPlane (f z) (fderiv ℝ g z) + B.precompL HPlane (fderiv ℝ f z) (g z)) z :=
    B.hasFDerivAt_of_bilinear h1.hasFDerivAt h2.hasFDerivAt
  rw [dSlab_eqOn i f hz, dSlab_eqOn i g hz]
  simp only [iterD_cons, iterD_nil, h3.fderiv]
  simp [add_comm]

/-- `C_b^∞` is stable under bilinear maps. -/
theorem CbPath.bilin (B : F →L[ℝ] G →L[ℝ] H) {f : HPlane → F} {g : HPlane → G}
    (hf : CbPath T f) (hg : CbPath T g) : CbPath T fun z => B (f z) (g z) := by
  refine ⟨(B.contDiff.comp_contDiffOn hf.1).clm_apply hg.1, fun J => ?_⟩
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, fun z hz => absurd (hz.1.1.trans hz.1.2) (not_lt.2 hT)⟩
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
    have hf' := hf.dSlab hT i
    have hg' := hg.dSlab hT i
    obtain ⟨M, hM⟩ := ih hf' hg
    obtain ⟨N, hN⟩ := ih hf hg'
    refine ⟨M + N, fun z hz => ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun z => B (Magnetic.dSlab T i f z) (g z)) (slab T) :=
      ((B.contDiff.comp_contDiffOn hf'.1).clm_apply hg.1).mono (slab_subset_closed T)
    have h2 : ContDiffOn ℝ ∞ (fun z => B (f z) (Magnetic.dSlab T i g z)) (slab T) :=
      ((B.contDiff.comp_contDiffOn hf.1).clm_apply hg'.1).mono (slab_subset_closed T)
    rw [iterD_bilin_concat B hf.1 hg.1 J i hz,
      iterD_add_eqOn (isOpen_slab_path T) h1 h2 J hz]
    exact (norm_add_le _ _).trans (add_le_add (hM z hz) (hN z hz))

/-- `C_b^∞` multiplies `C^∞([0, T]; H^∞)` into itself. -/
theorem CbPath.bilin_hinf (B : F →L[ℝ] G →L[ℝ] H) {f : HPlane → F} {g : HPlane → G}
    (hf : CbPath T f) (hg : HinfPath T g) : HinfPath T fun z => B (f z) (g z) := by
  refine ⟨(B.contDiff.comp_contDiffOn hf.1).clm_apply hg.1, fun J => ?_⟩
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, ENNReal.zero_ne_top,
      fun t ht => absurd (ht.1.trans ht.2) (not_lt.2 hT)⟩
  induction J using List.reverseRecOn generalizing f g with
  | nil =>
    obtain ⟨M, hM⟩ := hf.2 []
    obtain ⟨N, hN, hgN⟩ := hg.2 []
    refine ⟨ENNReal.ofReal (‖B‖ * M) * N, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN,
      fun t ht => ?_⟩
    refine le_trans ?_ (mul_le_mul_right (hgN t ht) _)
    have hc : Continuous fun x : Plane => B (f (t, x)) (g (t, x)) :=
      (B.continuous.comp (continuous_slice_iterD (hf.1.mono (slab_subset_closed T)) []
        ht)).clm_apply
        (continuous_slice_iterD (hg.1.mono (slab_subset_closed T)) [] ht)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_) 2
    have h1 : ‖f (t, x)‖ ≤ M := hM (t, x) ⟨ht, mem_univ x⟩
    exact (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg B)) (norm_nonneg _))
  | append_singleton J i ih =>
    have hf' := hf.dSlab hT i
    have hg' := hg.dSlab hT i
    obtain ⟨M, hM, hMb⟩ := ih hf' hg
    obtain ⟨N, hN, hNb⟩ := ih hf hg'
    refine ⟨M + N, ENNReal.add_ne_top.2 ⟨hM, hN⟩, fun t ht => ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun z => B (Magnetic.dSlab T i f z) (g z)) (slab T) :=
      ((B.contDiff.comp_contDiffOn hf'.1).clm_apply hg.1).mono (slab_subset_closed T)
    have h2 : ContDiffOn ℝ ∞ (fun z => B (f z) (Magnetic.dSlab T i g z)) (slab T) :=
      ((B.contDiff.comp_contDiffOn hf.1).clm_apply hg'.1).mono (slab_subset_closed T)
    have heq : (fun x : Plane => iterD etx (J ++ [i]) (fun z => B (f z) (g z)) (t, x)) =
        (fun x => iterD etx J (fun z => B (Magnetic.dSlab T i f z) (g z)) (t, x)) +
          fun x => iterD etx J (fun z => B (f z) (Magnetic.dSlab T i g z)) (t, x) := by
      funext x
      have hz : (t, x) ∈ slab T := ⟨ht, mem_univ x⟩
      rw [iterD_bilin_concat B hf.1 hg.1 J i hz,
        iterD_add_eqOn (isOpen_slab_path T) h1 h2 J hz]
      rfl
    rw [heq]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (hMb t ht) (hNb t ht))

/-! ### Functions of `x` alone -/

/-- Derivatives of a function of `x` alone are zero or derivatives in `x`. -/
theorem iterD_etx_space {g : Plane → F} (hg : ContDiff ℝ ∞ g) (J : List (Option (Fin 2))) :
    (iterD etx J fun z : HPlane => g z.2) = 0 ∨
      ∃ K : List (Fin 2), (iterD etx J fun z : HPlane => g z.2) = fun z => iterD e K g z.2 := by
  induction J with
  | nil => exact Or.inr ⟨[], rfl⟩
  | cons i J ih =>
    rcases ih with h | ⟨K, h⟩
    · refine Or.inl ?_
      funext z
      rw [iterD_cons, h]
      simp
    · have hK : ContDiff ℝ ∞ (iterD e K g) :=
        contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hg.contDiffOn e K)
      have hd : ∀ z : HPlane, fderiv ℝ (fun w : HPlane => iterD e K g w.2) z (etx i) =
          fderiv ℝ (iterD e K g) z.2 (etx i).2 := by
        intro z
        have h' : HasFDerivAt (fun w : HPlane => iterD e K g w.2)
            ((fderiv ℝ (iterD e K g) z.2).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) z :=
          (hK.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
        rw [h'.fderiv]
        rfl
      cases i with
      | none =>
        refine Or.inl ?_
        funext z
        rw [iterD_cons, h]
        exact (hd z).trans (map_zero _)
      | some j =>
        refine Or.inr ⟨j :: K, ?_⟩
        funext z
        rw [iterD_cons, h]
        exact hd z

/-- Smooth functions of `x` with bounded derivatives are bounded smooth paths, constant in
time. -/
theorem cbPath_space {g : Plane → F} (hg : ContDiff ℝ ∞ g) (h : ∀ n, gradNorm n ⊤ g < ⊤) :
    CbPath T fun z : HPlane => g z.2 := by
  refine ⟨(hg.comp contDiff_snd).contDiffOn, fun J => ?_⟩
  rcases iterD_etx_space hg J with h0 | ⟨K, hK⟩
  · exact ⟨0, fun z _ => by simp [h0]⟩
  have hsm : ContDiff ℝ ∞ (iterD e K g) :=
    contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hg.contDiffOn e K)
  have hfin : eLpNorm (iterD e K g) ⊤ volume < ⊤ := by
    refine lt_of_le_of_lt ?_ (h K.length)
    have := Finset.single_le_sum
      (f := fun L : Fin K.length → Fin 2 => eLpNorm (iterD e (List.ofFn L) g) ⊤ volume)
      (fun _ _ => zero_le) (Finset.mem_univ K.get)
    simpa only [gradNorm, List.ofFn_get] using this
  set C := (eLpNorm (iterD e K g) ⊤ volume).toReal with hC
  have hae : ∀ᵐ x : Plane, ‖iterD e K g x‖ ≤ C := by
    have h1 := ae_le_eLpNormEssSup (f := iterD e K g) (μ := volume)
    rw [eLpNorm_exponent_top hsm.continuous.aestronglyMeasurable] at hfin hC
    filter_upwards [h1] with x hx
    rw [hC, ← toReal_eNorm]
    exact ENNReal.toReal_mono hfin.ne hx
  have hall : ∀ x : Plane, ‖iterD e K g x‖ ≤ C := by
    have hcl : IsClosed {x : Plane | ‖iterD e K g x‖ ≤ C} :=
      isClosed_le hsm.continuous.norm continuous_const
    intro x
    have := hcl.closure_eq ▸ (Measure.dense_of_ae hae) x
    exact this
  exact ⟨C, fun z _ => by rw [hK]; exact hall z.2⟩

/-- Functions in `H^∞` are paths in `C^∞([0, T]; H^∞)`, constant in time. -/
theorem hinfPath_space {g : Plane → F} (hg : Hinf g) : HinfPath T fun z : HPlane => g z.2 := by
  refine ⟨(hg.1.comp contDiff_snd).contDiffOn, fun J => ?_⟩
  rcases iterD_etx_space hg.1 J with h0 | ⟨K, hK⟩
  · refine ⟨0, ENNReal.zero_ne_top, fun t _ => ?_⟩
    rw [h0]
    exact le_of_eq eLpNorm_zero
  · refine ⟨_, (hg.2 K).eLpNorm_ne_top, fun t _ => ?_⟩
    rw [hK]

end Magnetic
