module

public import css_gwp.Paradifferential.Defs
import css_gwp.Paradifferential.Tension
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# The tension fields vanish as `s → 0⁺`

The tension fields of a smooth solution of (dP-CSS) are those of the slices at the heat-times `s`,
and the latter are given by derivatives within the closed box, which are continuous up to `s = 0`.
At `s = 0` they vanish since the slice solves (CSS).

## Main statements

* `IsSmoothDP.tendsto_tension`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `(Amp, CSS)|_{s=0} = (0, 0)` as a limit: the tension fields of a smooth solution of (dP-CSS)
tend to zero as `s → 0⁺`, for `0 < t < T`. -/
theorem IsSmoothDP.tendsto_tension {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (x : Plane) :
    Tendsto (fun s => schrTension lam A dt dx φ (s, (t, x))) (𝓝[>] 0) (𝓝 0) ∧
      ∀ j, Tendsto (fun s => ampTension A dt dx φ j (s, (t, x))) (𝓝[>] 0) (𝓝 0) := by
  set K : Set DSpace := dboxClosed T S with hK
  have hU : UniqueDiffOn ℝ K :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc hS)
      (UniqueDiffOn.prod (uniqueDiffOn_Icc hT) uniqueDiffOn_univ)
  have hslab : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hmaps : ∀ s ∈ Icc 0 S, MapsTo (fun y : HPlane => (s, y)) (slab T) K :=
    fun s hs y hy => ⟨hs, Ioo_subset_Icc_self hy.1, hy.2⟩
  -- derivatives of the slices, as derivatives within the closed box
  set dK : (DSpace → ℂ) → HPlane → DSpace → ℂ :=
    fun f v y => fderivWithin ℝ f K y (0, v) with hdK
  set dR : (DSpace → ℝ) → HPlane → DSpace → ℝ :=
    fun f v y => fderivWithin ℝ f K y (0, v) with hdR
  have slice : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : DSpace → F},
      ContDiffOn ℝ ∞ f K → ∀ s ∈ Icc 0 S, ∀ w ∈ slab T, ∀ v : HPlane,
      fderiv ℝ (fun y => f (s, y)) w v = fderivWithin ℝ f K (s, w) (0, v) := by
    intro F _ _ f hf s hs w hw v
    have h1 := (hf.differentiableOn (by simp) (s, w) (hmaps s hs hw)).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y => f (s, y))
        ((fderivWithin ℝ f K (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ HPlane)) (slab T) w :=
      h1.comp w (hasFDerivAt_prodMk_right s w).hasFDerivWithinAt (hmaps s hs)
    rw [(h2.hasFDerivAt (hslab.mem_nhds hw)).fderiv]
    rfl
  have smooth_d : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : DSpace → F},
      ContDiffOn ℝ ∞ f K → ∀ p : DSpace,
      ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ f K y p) K := by
    intro F _ _ f hf p
    exact (hf.fderivWithin hU (by simp)).clm_apply contDiffOn_const
  have hAc : ∀ p : DSpace, ContDiffOn ℝ ∞ (fun y => A y p) K := fun p =>
    h.smooth_A.clm_apply contDiffOn_const
  -- covariant derivatives and curvatures
  set D : HPlane → (DSpace → ℂ) → DSpace → ℂ :=
    fun v f y => dK f v y - Complex.I * (A y (0, v) : ℂ) * f y with hD
  set C : HPlane → HPlane → DSpace → ℝ :=
    fun v u y => dR (fun q => A q (0, u)) v y - dR (fun q => A q (0, v)) u y with hC
  have smooth_D : ∀ {f : DSpace → ℂ}, ContDiffOn ℝ ∞ f K → ∀ v, ContDiffOn ℝ ∞ (D v f) K := by
    intro f hf v
    exact (smooth_d hf (0, v)).sub ((contDiffOn_const.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hAc (0, v)))).mul hf)
  have smooth_C : ∀ v u, ContDiffOn ℝ ∞ (C v u) K := fun v u =>
    (smooth_d (hAc (0, u)) (0, v)).sub (smooth_d (hAc (0, v)) (0, u))
  have hDs : ∀ {f : DSpace → ℂ}, ContDiffOn ℝ ∞ f K → ∀ v, ∀ s ∈ Icc 0 S, ∀ w ∈ slab T,
      covD (A.atS s) v (fun y => f (s, y)) w = D v f (s, w) := by
    intro f hf v s hs w hw
    rw [covD_apply, slice hf s hs w hw]
    rfl
  have hDD : ∀ v, ∀ s ∈ Icc 0 S, ∀ w ∈ slab T,
      covD (A.atS s) v (covD (A.atS s) v fun y => φ (s, y)) w = D v (D v φ) (s, w) := by
    intro v s hs w hw
    have he : covD (A.atS s) v (fun y => φ (s, y)) =ᶠ[𝓝 w] fun y => D v φ (s, y) := by
      filter_upwards [hslab.mem_nhds hw] with y hy using hDs h.smooth_φ v s hs y hy
    rw [covD_congr_of_eventuallyEq he]
    exact hDs (smooth_D h.smooth_φ v) v s hs w hw
  have hCs : ∀ v u, ∀ s ∈ Icc 0 S, ∀ w ∈ slab T, curv (A.atS s) v u w = C v u (s, w) := by
    intro v u s hs w hw
    have e1 := slice (hAc (0, u)) s hs w hw v
    have e2 := slice (hAc (0, v)) s hs w hw u
    rw [curv_apply]
    exact congrArg₂ (· - ·) e1 e2
  have hdC : ∀ v u p, ∀ s ∈ Icc 0 S, ∀ w ∈ slab T,
      fderiv ℝ (curv (A.atS s) v u) w p = dR (C v u) p (s, w) := by
    intro v u p s hs w hw
    have he : curv (A.atS s) v u =ᶠ[𝓝 w] fun y => C v u (s, y) := by
      filter_upwards [hslab.mem_nhds hw] with y hy using hCs v u s hs y hy
    rw [he.fderiv_eq]
    exact slice (smooth_C v u) s hs w hw p
  -- the tension fields, continuous on the closed box
  set G : DSpace → ℂ := fun y => Complex.I * D es φ y + ∑ j, D (ex j) (D (ex j) φ) y +
    ((lam / 2 * (1 - ‖φ y‖ ^ 2) : ℝ) : ℂ) * φ y with hG
  set H : Fin 2 → DSpace → ℝ := fun j y => C es (ex j) y +
    ∑ k, eps j k * ((conj (φ y) * D (ex k) φ y).im +
      ∑ l, dR (C (ex l) (ex k)) (ex l) y) with hH
  have hGs : ∀ s ∈ Icc 0 S, ∀ w ∈ slab T,
      schrTension lam (A.atS s) es ex (fun y => φ (s, y)) w = G (s, w) := by
    intro s hs w hw
    simp only [schrTension, covLap, hDD _ s hs w hw, hDs h.smooth_φ es s hs w hw, hG]
  have hHs : ∀ j, ∀ s ∈ Icc 0 S, ∀ w ∈ slab T,
      ampTension (A.atS s) es ex (fun y => φ (s, y)) j w = H j (s, w) := by
    intro j s hs w hw
    simp only [ampTension, current, hCs _ _ s hs w hw, hdC _ _ _ s hs w hw,
      hDs h.smooth_φ _ s hs w hw, hH]
  have cG : ContinuousOn G K := by
    have c1 := (smooth_D h.smooth_φ es).continuousOn
    have c2 : ∀ j, ContinuousOn (D (ex j) (D (ex j) φ)) K := fun j =>
      (smooth_D (smooth_D h.smooth_φ _) _).continuousOn
    have c3 := h.smooth_φ.continuousOn
    exact ((continuousOn_const.mul c1).add (continuousOn_finsetSum _ fun j _ => c2 j)).add
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        (continuousOn_const.sub (c3.norm.pow 2)))).mul c3)
  have cH : ∀ j, ContinuousOn (H j) K := by
    intro j
    refine (smooth_C _ _).continuousOn.add (continuousOn_finsetSum _ fun k _ => ?_)
    refine continuousOn_const.mul (ContinuousOn.add ?_ (continuousOn_finsetSum _ fun l _ => ?_))
    · exact Complex.continuous_im.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn h.smooth_φ.continuousOn).mul
          (smooth_D h.smooth_φ _).continuousOn)
    · exact (smooth_d (smooth_C _ _) _).continuousOn
  -- conclusion
  have hw : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ _⟩
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have h0 := solvesCSS_iff_tension.1 (h.css _ hw)
  have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 S := Ioo_mem_nhdsGT hS
  have path : Tendsto (fun s : ℝ => ((s, (t, x)) : DSpace)) (𝓝[>] 0) (𝓝[K] (0, (t, x))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((Continuous.prodMk_left ((t, x) : HPlane)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [hIoo] with s hs using hmaps s (Ioo_subset_Icc_self hs) hw
  have lim : ∀ {F : Type} [NormedAddCommGroup F] {f : DSpace → F}, ContinuousOn f K →
      f (0, (t, x)) = 0 → Tendsto (fun s : ℝ => f (s, (t, x))) (𝓝[>] 0) (𝓝 0) := by
    intro F _ f hf hf0
    have := (hf _ (hmaps 0 h0S hw)).tendsto.comp path
    rwa [hf0] at this
  have hbox : IsOpen (dbox T S) := isOpen_Ioo.prod hslab
  have hsub : dbox T S ⊆ K := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
  have hat := schrTension_atS (lam := lam) hbox (h.smooth_A.mono hsub) (h.smooth_φ.mono hsub)
  refine ⟨?_, fun j => ?_⟩
  · refine (lim cG ?_).congr' ?_
    · rw [← hGs 0 h0S _ hw]
      exact h0.1
    · filter_upwards [hIoo] with s hs
      rw [(hat (s, (t, x)) ⟨hs, hw⟩).1]
      exact (hGs s (Ioo_subset_Icc_self hs) _ hw).symm
  · refine (lim (cH j) ?_).congr' ?_
    · rw [← hHs j 0 h0S _ hw]
      exact h0.2 j
    · filter_upwards [hIoo] with s hs
      rw [(hat (s, (t, x)) ⟨hs, hw⟩).2 j]
      exact (hHs j s (Ioo_subset_Icc_self hs) _ hw).symm

end Magnetic
