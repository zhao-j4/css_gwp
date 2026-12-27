module

public import css_gwp.Gauge.Defs
public import css_gwp.Paradifferential.Box.Basic
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Configurations.ConnSmooth.Sobolev
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Regular gauge functions on the box

Derivatives of smooth functions on the closed box `[0, T] × ℝ² × [0, S]`: the slices in `x` and in
`t`, the symmetry of the second derivatives, and the classes `HinfBox` of the derivatives of a
regular gauge function. The last statement is a sufficient condition for `IsRegularGauge`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T S : ℝ}

/-- The derivative of a slice in `x` of a function smooth on the closed box, also at the
boundary. -/
theorem hasFDerivAt_slice_box {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (x : Plane) :
    HasFDerivAt (fun y : Plane => f (s, (t, y)))
      ((fderivWithin ℝ f (dboxClosed T S) (s, (t, x))).comp
        ((ContinuousLinearMap.inr ℝ ℝ HPlane).comp (ContinuousLinearMap.inr ℝ ℝ Plane))) x := by
  have hm : ∀ y : Plane, ((s, (t, y)) : DSpace) ∈ dboxClosed T S := fun y => ⟨hs, ht, mem_univ y⟩
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (dboxClosed T S) (s, (t, x))) (dboxClosed T S)
      (s, (t, x)) := (hf.differentiableOn (by simp) _ (hm x)).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun y : Plane => ((s, (t, y)) : DSpace))
      ((ContinuousLinearMap.inr ℝ ℝ HPlane).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
    (hasFDerivAt_prodMk_right s (t, x)).comp x (hasFDerivAt_prodMk_right t x)
  exact hasFDerivWithinAt_univ.1 (h1.comp x h2.hasFDerivWithinAt fun y _ => hm y)

/-- `∂_k` of a slice is `dBox` in the direction `∂_k`. -/
theorem fderiv_slice_box {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (x : Plane) (k : Fin 2) :
    fderiv ℝ (fun y : Plane => f (s, (t, y))) x (e k) =
      dBox T S (some (some k)) f (s, (t, x)) := by
  rw [(hasFDerivAt_slice_box hf hs ht x).fderiv]
  rfl

/-- The derivative in `t` of a function smooth on the closed box, at fixed `s` and `x`. -/
theorem hasDerivWithinAt_time_box {f : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivWithinAt (fun r : ℝ => f (s, (r, x))) (dBox T S (some none) f (s, (t, x)))
      (Icc 0 T) t := by
  have hm : ∀ r ∈ Icc 0 T, ((s, (r, x)) : DSpace) ∈ dboxClosed T S :=
    fun r hr => ⟨hs, hr, mem_univ x⟩
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (dboxClosed T S) (s, (t, x))) (dboxClosed T S)
      (s, (t, x)) := (hf.differentiableOn (by simp) _ (hm t ht)).hasFDerivWithinAt
  have h2 : HasDerivAt (fun r : ℝ => ((s, (r, x)) : DSpace)) dt t :=
    (hasDerivAt_const t s).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h1.comp_hasDerivWithinAt t h2.hasDerivWithinAt hm

/-- The second derivatives of a smooth function on the closed box commute. -/
theorem dBox_comm_eqOn (hT : 0 < T) (hS : 0 < S) {f : DSpace → F}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (i j : Option (Option (Fin 2))) :
    EqOn (dBox T S i (dBox T S j f)) (dBox T S j (dBox T S i f)) (dboxClosed T S) := by
  have key : ∀ i j : Option (Option (Fin 2)), ∀ z ∈ dbox T S,
      dBox T S i (dBox T S j f) z = fderiv ℝ (fderiv ℝ f) z (dstx i) (dstx j) := by
    intro i j z hz
    have hev : dBox T S j f =ᶠ[𝓝 z] fun w => fderiv ℝ f w (dstx j) := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
      exact dBox_eq j hw
    have h2 : ContDiffAt ℝ 2 f z :=
      (hf.contDiffAt (dboxClosed_mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
    have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [dBox_eq i hz, hev.fderiv_eq, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have hopen : EqOn (dBox T S i (dBox T S j f)) (dBox T S j (dBox T S i f)) (dbox T S) := by
    intro z hz
    have h2 : ContDiffAt ℝ 2 f z :=
      (hf.contDiffAt (dboxClosed_mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
    rw [key i j z hz, key j i z hz]
    exact (h2.isSymmSndFDerivAt (by simp)).eq _ _
  refine hopen.of_subset_closure
    (contDiffOn_dBox hT hS (contDiffOn_dBox hT hS hf j) i).continuousOn
    (contDiffOn_dBox hT hS (contDiffOn_dBox hT hS hf i) j).continuousOn
    (dbox_subset_closed T S) ?_
  unfold dboxClosed dbox slab
  rw [closure_prod_eq, closure_prod_eq, closure_Ioo hS.ne, closure_Ioo hT.ne, closure_univ]

/-- Only the values on the open box matter for `C^∞_{t,s} H^∞_x`. -/
theorem BoundedHinfDP.congr_eqOn_dbox {f g : DSpace → F} (hf : BoundedHinfDP T S f)
    (h : EqOn g f (dbox T S)) : BoundedHinfDP T S g := by
  intro J
  obtain ⟨M, hM, hfM⟩ := hf J
  refine ⟨M, hM, fun s hs t ht => ?_⟩
  have heq : (fun x : Plane => iterD dstx J g (s, (t, x))) =
      fun x => iterD dstx J f (s, (t, x)) := by
    funext x
    exact iterD_congr (isOpen_dbox T S) h J ⟨hs, ht, mem_univ x⟩
  rw [heq]
  exact hfM s hs t ht

/-- A function which is smooth on the closed box and agrees on the open box with a function of
`C^∞_{t,s} H^∞_x` belongs to `HinfBox`. -/
theorem hinfBox_of_eqOn_dbox {f g : DSpace → F} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (hg : BoundedHinfDP T S g) (h : EqOn f g (dbox T S)) : HinfBox T S f :=
  ⟨hf, hg.congr_eqOn_dbox h⟩

/-- `H^∞ ⊂ L⁴` on the plane. -/
theorem Hinf.memLp_four_volume {f : Plane → ℝ} (hf : Hinf f) : MemLp f 4 volume := by
  obtain ⟨C, hC⟩ := eLpNorm_four_le_of_weak
  refine (hC f (fun j x => fderiv ℝ f x (e j)) (hf.2 []) (fun j => hf.2 [j]) fun j => ?_).1
  exact hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
    (hf.1.of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)

namespace IsRegularGauge

variable {χ : DSpace → ℝ}

/-- `∂_tχ ∈ C^∞_{t,s} H^∞_x` on the closed box. -/
theorem hinfBox_dt (h : IsRegularGauge T S χ) (hT : 0 < T) (hS : 0 < S) :
    HinfBox T S (Magnetic.dBox T S (some none) χ) :=
  hinfBox_of_eqOn_dbox (contDiffOn_dBox hT hS h.smooth _) h.deriv_t
    fun _ hz => dBox_eq _ hz

/-- `∂_sχ ∈ C^∞_{t,s} H^∞_x` on the closed box. -/
theorem hinfBox_ds (h : IsRegularGauge T S χ) (hT : 0 < T) (hS : 0 < S) :
    HinfBox T S (Magnetic.dBox T S none χ) :=
  hinfBox_of_eqOn_dbox (contDiffOn_dBox hT hS h.smooth _) h.deriv_s
    fun _ hz => dBox_eq _ hz

/-- `∂_j∂_kχ ∈ C^∞_{t,s} H^∞_x` on the closed box. -/
theorem hinfBox_dxx (h : IsRegularGauge T S χ) (hT : 0 < T) (hS : 0 < S) (j k : Fin 2) :
    HinfBox T S (Magnetic.dBox T S (some (some j)) (Magnetic.dBox T S (some (some k)) χ)) := by
  refine hinfBox_of_eqOn_dbox
    (contDiffOn_dBox hT hS (contDiffOn_dBox hT hS h.smooth _) _) (h.deriv_xx j k) fun z hz => ?_
  have hev : Magnetic.dBox T S (some (some k)) χ =ᶠ[𝓝 z] fun w => fderiv ℝ χ w (dx k) := by
    filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
    exact dBox_eq _ hw
  rw [dBox_eq _ hz, hev.fderiv_eq]
  rfl

end IsRegularGauge

/-- A smooth function with `∇_{t,x,s}χ ∈ C^∞_{t,s} H^∞_x` is a regular gauge transformation. -/
theorem IsRegularGauge.of_hinf {T S : ℝ} (hT : 0 < T) (hS : 0 < S) {χ : DSpace → ℝ}
    (hχ : ContDiffOn ℝ ∞ χ (dboxClosed T S))
    (h : ∀ i, BoundedHinfDP T S fun z => fderiv ℝ χ z (dstx i)) : IsRegularGauge T S χ := by
  have hb : ∀ i, HinfBox T S (Magnetic.dBox T S i χ) := fun i =>
    hinfBox_of_eqOn_dbox (contDiffOn_dBox hT hS hχ i) (h i) fun _ hz => dBox_eq i hz
  refine ⟨hχ, h (some none), h none, fun j k => ?_, fun t ht s hs k => ?_⟩
  · refine ((hb (some (some k))).dBox hT hS (some (some j))).2.congr_eqOn_dbox fun z hz => ?_
    have hev : Magnetic.dBox T S (some (some k)) χ =ᶠ[𝓝 z] fun w => fderiv ℝ χ w (dx k) := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
      exact dBox_eq _ hw
    change _ = Magnetic.dBox T S (some (some j)) (Magnetic.dBox T S (some (some k)) χ) z
    rw [dBox_eq _ hz, hev.fderiv_eq]
    rfl
  · have h1 := (((hb (some (some k))).slice hT hS).1 s hs t ht).memLp_four_volume
    rwa [funext fun x => fderiv_slice_box hχ hs ht x k]

end Magnetic
