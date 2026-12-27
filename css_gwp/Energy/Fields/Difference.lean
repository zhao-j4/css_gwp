module

public import css_gwp.Energy.Defs
public import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Paradifferential.Box.Sup
import css_gwp.Paradifferential.HeatParam
import css_gwp.Paradifferential.SolutionFields
import css_gwp.Gauge.Primitive
import css_gwp.Gauge.Potentials.Basic
import css_gwp.Gauge.Potentials.Decomp
import css_gwp.Strichartz.Energy.Paths
import css_gwp.Picard.Path.Basic
import css_gwp.Picard.Path.Bounded
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.MaximumPrinciple
import css_gwp.Magnetic.ExpGrowth
import css_gwp.Magnetic.Heat.HeatBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The variation of a smooth solution of (dP-CSS) in the heat-time

For a smooth solution of (dP-CSS), `A_x(s) - A_x(0)` and `φ(s) - φ(0)` belong to
`C^∞([0, S] × [0, T]; H^∞)`. For the potential this follows from (dP-A). The difference
`φ(s) - φ(0)` solves a linear heat equation in `s` with zero data, and it is identified with the
solution given by `exists_heat_param` by the parabolic maximum principle.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- `A_l(s) - A_l(0) ∈ C^∞([0, S] × [0, T]; H^∞)`. -/
theorem IsSmoothDP.hinfBox_connX_sub_zero (h : IsSmoothDP lam T S A φ X) (hT : 0 < T)
    (hS : 0 < S) (l : Fin 2) :
    HinfBox T S fun z => connX A l z - connX A l (0, z.2) := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hSS : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have hF : HinfBox T S (heatX T S A l) :=
    (h.hinf_connS.dBox hT hS _).add ((h.hinf_dCurv hT hS 0 l).add (h.hinf_dCurv hT hS 1 l))
  have hP := hF.primitive_s hT hS
  refine (((hP.slice_s hT hS h0).box S).sub hP).congr ?_
  rintro ⟨s, t, x⟩ ⟨hs, ht, -⟩
  have hftc := sub_eq_integral_dBox_s hT hS (h.smooth_connX l) ht x h0 hs
  have heq : EqOn (dBox T S none (connX A l)) (heatX T S A l) (dboxClosed T S) :=
    eqOn_dboxClosed hT hS (contDiffOn_dBox hT hS (h.smooth_connX l) none).continuousOn
      hF.1.continuousOn fun z hz => h.dBox_s_connX l hz
  have hint : (∫ r in (0 : ℝ)..s, dBox T S none (connX A l) (r, (t, x))) =
      ∫ r in (0 : ℝ)..s, heatX T S A l (r, (t, x)) :=
    intervalIntegral.integral_congr fun r hr =>
      heq ⟨uIcc_subset_Icc h0 hs hr, ht, mem_univ x⟩
  rw [hint] at hftc
  have hc : ContinuousOn (fun r => heatX T S A l (r, (t, x))) (Icc 0 S) :=
    hF.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => ⟨hr, ht, mem_univ x⟩
  have hi : ∀ a ∈ Icc 0 S, ∀ b ∈ Icc 0 S,
      IntervalIntegrable (fun r => heatX T S A l (r, (t, x))) volume a b := fun a ha b hb =>
    (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 0 h0 s hs) (hi s hs S hSS)
  change connX A l (s, (t, x)) - connX A l (0, (t, x)) =
    (∫ r in (0 : ℝ)..S, heatX T S A l (r, (t, x))) -
      ∫ r in s..S, heatX T S A l (r, (t, x))
  linear_combination hftc + hadd

/-- `A_l ∈ C_b^∞` on the closed box. -/
private theorem IsSmoothDP.cbBox_connX (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (l : Fin 2) : CbBox T S (connX A l) := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have h1 : CbPath T fun w => connX A l (0, w) := h.cbPath_paraPot hT hS h0 l
  refine ((h1.box S).add ((h.hinfBox_connX_sub_zero hT hS l).cb hT hS)).congr fun z _ => ?_
  ring

/-- The operator `i A_s + 𝐃^l 𝐃_l` on the closed box. -/
private noncomputable def heatOp (T S : ℝ) (A : DConn) (f : DSpace → ℂ) (z : DSpace) : ℂ :=
  Complex.I * (A z ds : ℂ) * f z + ∑ l, boxD T S A l (boxD T S A l f) z

private theorem boxD_sub_eqOn (hT : 0 < T) (hS : 0 < S) {f g : DSpace → ℂ}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (hg : ContDiffOn ℝ ∞ g (dboxClosed T S))
    (l : Fin 2) : EqOn (boxD T S A l fun z => f z - g z)
      (fun z => boxD T S A l f z - boxD T S A l g z) (dboxClosed T S) := by
  intro z hz
  have h1 : dBox T S (some (some l)) (fun w => f w - g w) z =
      dBox T S (some (some l)) f z - dBox T S (some (some l)) g z := by
    simp only [dBox]
    rw [fderivWithin_fun_sub (uniqueDiffOn_dboxClosed hT hS z hz)
      (hf.differentiableOn (by simp) z hz) (hg.differentiableOn (by simp) z hz)]
    rfl
  simp only [boxD, h1]
  ring

private theorem boxD_congr {f g : DSpace → ℂ} (h : EqOn f g (dboxClosed T S)) {z : DSpace}
    (hz : z ∈ dboxClosed T S) (l : Fin 2) : boxD T S A l f z = boxD T S A l g z := by
  unfold boxD dBox
  rw [fderivWithin_congr h (h hz), h hz]

private theorem heatOp_sub (hT : 0 < T) (hS : 0 < S) (hA : ContDiffOn ℝ ∞ A (dboxClosed T S))
    {f g : DSpace → ℂ} (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (hg : ContDiffOn ℝ ∞ g (dboxClosed T S)) {z : DSpace} (hz : z ∈ dboxClosed T S) :
    heatOp T S A (fun w => f w - g w) z = heatOp T S A f z - heatOp T S A g z := by
  have h2 : ∀ l, boxD T S A l (boxD T S A l fun w => f w - g w) z =
      boxD T S A l (boxD T S A l f) z - boxD T S A l (boxD T S A l g) z := by
    intro l
    have h3 := boxD_sub_eqOn (A := A) hT hS hf hg l
    have h4 : boxD T S A l (boxD T S A l fun w => f w - g w) z =
        boxD T S A l (fun w => boxD T S A l f w - boxD T S A l g w) z :=
      boxD_congr h3 hz l
    rw [h4]
    exact boxD_sub_eqOn hT hS (contDiffOn_boxD hT hS hA hf l) (contDiffOn_boxD hT hS hA hg l) l hz
  simp only [heatOp, Fin.sum_univ_two, h2]
  ring

/-- On the open box `heatOp` is the linear operator `Δ + b^k ∂_k + c`. -/
private theorem heatOp_eq_linear
    (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) {f : DSpace → ℂ}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {z : DSpace} (hz : z ∈ dbox T S) :
    heatOp T S A f z = lap dx f z +
      (∑ k, (-2 * Complex.I * (connX A k z : ℂ)) * fderiv ℝ f z (dx k)) +
      (Complex.I * (A z ds : ℂ) - Complex.I * (∑ k, (dConn T S A k k z : ℂ)) -
        ∑ k, (connX A k z : ℂ) * (connX A k z : ℂ)) * f z := by
  have hO := (isOpen_dbox T S).mem_nhds hz
  have hzc := dbox_subset_closed T S hz
  have key : ∀ l, boxD T S A l (boxD T S A l f) z =
      fderiv ℝ (fun y => fderiv ℝ f y (dx l)) z (dx l)
        - 2 * Complex.I * (connX A l z : ℂ) * fderiv ℝ f z (dx l)
        - Complex.I * (dConn T S A l l z : ℂ) * f z
        - (connX A l z : ℂ) * (connX A l z : ℂ) * f z := by
    intro l
    have hfc : ContDiffAt ℝ ∞ f z := hf.contDiffAt (dboxClosed_mem_nhds hz)
    have ha : HasFDerivAt (connX A l) (fderiv ℝ (connX A l) z) z :=
      (((hA.clm_apply contDiffOn_const).contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
    have hd1 : HasFDerivAt f (fderiv ℝ f z) z := (hfc.differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasFDerivAt (fun y => fderiv ℝ f y (dx l))
        (fderiv ℝ (fun y => fderiv ℝ f y (dx l)) z) z :=
      ((((hfc.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt
        (by simp))).hasFDerivAt
    have e1 : boxD T S A l f =ᶠ[𝓝 z] fun y => fderiv ℝ f y (dx l) -
        Complex.I * (connX A l y : ℂ) * f y := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with y hy
      rw [boxD, dBox_eq _ hy]
      rfl
    have hd3 := hd2.fun_sub (((Complex.ofRealCLM.hasFDerivAt.comp z ha).const_mul
      Complex.I).fun_mul hd1)
    have e2 : fderiv ℝ (boxD T S A l f) z (dx l) =
        fderiv ℝ (fun y => fderiv ℝ f y (dx l)) z (dx l)
          - (Complex.I * (connX A l z : ℂ) * fderiv ℝ f z (dx l)
            + f z * (Complex.I * (dConn T S A l l z : ℂ))) := by
      have e3 : dConn T S A l l z = fderiv ℝ (connX A l) z (dx l) := dBox_eq _ hz
      rw [e1.fderiv_eq, e3]
      exact DFunLike.congr_fun hd3.fderiv (dx l)
    have e4 : boxD T S A l (boxD T S A l f) z = fderiv ℝ (boxD T S A l f) z (dx l) -
        Complex.I * (connX A l z : ℂ) * boxD T S A l f z := by
      conv_lhs => rw [boxD, dBox_eq _ hz]
      rfl
    rw [e4, e2, e1.eq_of_nhds]
    linear_combination ((connX A l z : ℂ) * (connX A l z : ℂ) * f z) * Complex.I_mul_I
  simp only [heatOp, lap, Fin.sum_univ_two, key]
  ring

/-- (dP-φ) on the open box: `∂_s φ = (i A_s + 𝐃^l 𝐃_l) φ`. -/
private theorem IsSmoothDP.fderiv_s_eq (h : IsSmoothDP lam T S A φ X) {z : DSpace}
    (hz : z ∈ dbox T S) : fderiv ℝ φ z ds = heatOp T S A φ z := by
  have hsc := (h.heat z hz).scalar
  have h1 : covLap A dx φ z = ∑ l, boxD T S A l (boxD T S A l φ) z := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have he : boxD T S A l φ =ᶠ[𝓝 z] covD A (dx l) φ := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with y hy
      rw [boxD, dBox_eq _ hy]
      rfl
    conv_rhs => rw [boxD, dBox_eq _ hz]
    rw [he.fderiv_eq, he.eq_of_nhds]
    rfl
  rw [h1, covD_apply] at hsc
  rw [heatOp]
  linear_combination hsc

/-- `φ(s) - φ(0) ∈ C^∞([0, S] × [0, T]; H^∞)`. -/
theorem IsSmoothDP.hinfBox_sub_zero (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S) :
    HinfBox T S fun z => φ z - φ (0, z.2) := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  set g : DSpace → ℂ := fun z => φ (0, z.2) with hg
  have hfields := (h.isSmoothSolution_zero hT hS).fields_of_solution hT
  have hφb : CbPath T fun w => φ (0, w) := hfields.2.1
  have hgb : CbBox T S g := hφb.box S
  have hgsm : ContDiffOn ℝ ∞ g (dboxClosed T S) := hgb.1
  -- the covariant derivatives of the data
  have hchi : ∀ l, HinfBox T S (boxD T S A l g) := by
    intro l
    set ψ : HPlane → ℂ := fun w =>
      covD (sliceA (A.atS 0) w.1) (e l) (sl (fun y => φ (0, y)) w.1) w.2 with hψ
    have hψP : HinfPath T ψ := hfields.2.2.2.2.1 l
    have hα := h.hinfBox_connX_sub_zero hT hS l
    have hαg := CbBox.bilin_hinf (ContinuousLinearMap.mul ℝ ℂ) hT hS hgb
      (hα.clm (Complex.I • Complex.ofRealCLM))
    refine ((hψP.box S).sub hαg).congr ?_
    refine eqOn_dboxClosed hT hS (contDiffOn_boxD hT hS h.smooth_A hgsm l).continuousOn
      ((hψP.box S).sub hαg).1.continuousOn fun z hz => ?_
    have hzc := dbox_subset_closed T S hz
    have hd : fderiv ℝ g z (dx l) =
        fderiv ℝ (fun y : Plane => φ (0, (z.2.1, y))) z.2.2 (e l) := by
      have hd1 : DifferentiableAt ℝ g z :=
        (hgsm.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
      have h2 : HasFDerivAt (fun y : Plane => ((z.1, (z.2.1, y)) : DSpace))
          ((ContinuousLinearMap.inr ℝ ℝ HPlane).comp (ContinuousLinearMap.inr ℝ ℝ Plane))
          z.2.2 :=
        (hasFDerivAt_prodMk_right z.1 (z.2.1, z.2.2)).comp z.2.2
          (hasFDerivAt_prodMk_right z.2.1 z.2.2)
      have h3 : HasFDerivAt (fun y : Plane => φ (0, (z.2.1, y)))
          ((fderiv ℝ g z).comp
            ((ContinuousLinearMap.inr ℝ ℝ HPlane).comp (ContinuousLinearMap.inr ℝ ℝ Plane)))
          z.2.2 := by
        have hd2 : HasFDerivAt g (fderiv ℝ g z) (z.1, (z.2.1, z.2.2)) := hd1.hasFDerivAt
        exact HasFDerivAt.comp (g := g) (f := fun y : Plane => ((z.1, (z.2.1, y)) : DSpace))
          z.2.2 hd2 h2
      rw [h3.fderiv]
      rfl
    change dBox T S (some (some l)) g z - Complex.I * (A z (dx l) : ℂ) * g z =
      ψ z.2 - g z * (Complex.I * ((connX A l z - connX A l (0, z.2) : ℝ) : ℂ))
    have e1 : ψ z.2 = fderiv ℝ g z (dx l) -
        Complex.I * (connX A l (0, z.2) : ℂ) * g z := by
      rw [hd]
      rfl
    rw [e1, dBox_eq _ hz, Complex.ofReal_sub]
    simp only [dstx, dtx, connX]
    ring
  -- the source
  have ha : ∀ l, CbBox T S fun z => Complex.I * (connX A l z : ℂ) := fun l =>
    (h.cbBox_connX hT hS l).clm (Complex.I • Complex.ofRealCLM)
  have hchi2 : ∀ l, HinfBox T S (boxD T S A l (boxD T S A l g)) := fun l =>
    ((hchi l).dBox hT hS (some (some l))).sub
      (CbBox.bilin_hinf (ContinuousLinearMap.mul ℝ ℂ) hT hS (ha l) (hchi l))
  have hAs : HinfBox T S fun z => Complex.I * (A z ds : ℂ) :=
    h.hinf_connS.clm (Complex.I • Complex.ofRealCLM)
  have hf : HinfBox T S (heatOp T S A g) := by
    have h1 := CbBox.bilin_hinf (ContinuousLinearMap.mul ℝ ℂ) hT hS hgb hAs
    refine (h1.add ((hchi2 0).add (hchi2 1))).congr fun z _ => ?_
    simp only [heatOp, Fin.sum_univ_two, ContinuousLinearMap.mul_apply']
    ring
  -- the linear heat equation
  have hb : ∀ k : Fin 2, CbBox T S fun z => -2 * Complex.I * (connX A k z : ℂ) := fun k =>
    ((ha k).clm ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℂ)).congr fun z _ => by
      simp only [smul_apply, ContinuousLinearMap.id_apply, Complex.real_smul]
      push_cast
      ring
  have hsq : ∀ k : Fin 2, CbBox T S fun z => (connX A k z : ℂ) * (connX A k z : ℂ) := fun k =>
    have h1 : CbBox T S fun z => (connX A k z : ℂ) :=
      (h.cbBox_connX hT hS k).clm Complex.ofRealCLM
    CbBox.bilin (ContinuousLinearMap.mul ℝ ℂ) hT hS h1 h1
  have hdiv : ∀ k : Fin 2, CbBox T S fun z => Complex.I * (dConn T S A k k z : ℂ) := fun k =>
    ((h.hinf_dConn hT hS k k).cb hT hS).clm (Complex.I • Complex.ofRealCLM)
  have hc : CbBox T S fun z => Complex.I * (A z ds : ℂ) -
      Complex.I * (∑ k, (dConn T S A k k z : ℂ)) -
      ∑ k, (connX A k z : ℂ) * (connX A k z : ℂ) := by
    refine (((hAs.cb hT hS).sub ((hdiv 0).add (hdiv 1))).sub ((hsq 0).add (hsq 1))).congr
      fun z _ => ?_
    simp only [Fin.sum_univ_two]
    ring
  obtain ⟨u, hu, hu0, hueq⟩ := exists_heat_param hT hS hb hc hf
  set w : DSpace → ℂ := fun z => φ z - g z - u z with hw
  have hφg : ContDiffOn ℝ ∞ (fun z => φ z - g z) (dboxClosed T S) := h.smooth_φ.sub hgsm
  have hwsm : ContDiffOn ℝ ∞ w (dboxClosed T S) := hφg.sub hu.1
  have hweq : ∀ z ∈ dbox T S, fderiv ℝ w z ds = heatOp T S A w z := by
    intro z hz
    have hzc := dbox_subset_closed T S hz
    have hd : ∀ {f : DSpace → ℂ}, ContDiffOn ℝ ∞ f (dboxClosed T S) → DifferentiableAt ℝ f z :=
      fun hf => (hf.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
    have hgs : fderiv ℝ g z ds = 0 := by
      have h2 : HasFDerivAt g ((fderiv ℝ (fun y => φ (0, y)) z.2).comp
          (ContinuousLinearMap.snd ℝ ℝ HPlane)) z := by
        have h3 : DifferentiableAt ℝ (fun y => φ (0, y)) z.2 :=
          ((hφb.1.mono (slab_subset_closed T)).contDiffAt
            ((isOpen_slab_path T).mem_nhds hz.2)).differentiableAt (by simp)
        exact h3.hasFDerivAt.comp z hasFDerivAt_snd
      rw [h2.fderiv]
      exact map_zero (fderiv ℝ (fun y => φ (0, y)) z.2)
    have h1 : fderiv ℝ w z ds = fderiv ℝ φ z ds - fderiv ℝ g z ds - fderiv ℝ u z ds := by
      rw [hw, fderiv_fun_sub (hd hφg) (hd hu.1), fderiv_fun_sub (hd h.smooth_φ) (hd hgsm)]
      rfl
    have h2 : heatOp T S A w z = heatOp T S A φ z - heatOp T S A g z - heatOp T S A u z := by
      rw [hw, heatOp_sub hT hS h.smooth_A hφg hu.1 hzc,
        heatOp_sub hT hS h.smooth_A h.smooth_φ hgsm hzc]
    have h3 : fderiv ℝ u z ds = heatOp T S A u z + heatOp T S A g z := by
      rw [hueq z hz, heatOp_eq_linear h.smooth_A hu.1 hz]
    rw [h1, h2, hgs, h3, h.fderiv_s_eq hz]
    ring
  -- `w` is bounded and vanishes at `s = 0`
  obtain ⟨B1, -, hB1⟩ := h.exists_norm_boxDs_le hS []
  obtain ⟨B2, hB2⟩ := hgb.2 []
  obtain ⟨B3, hB3⟩ := (hu.cb hT hS).2 []
  have hwb : ∀ z ∈ dbox T S, ‖w z‖ ≤ B1 + B2 + B3 := by
    rintro ⟨s, t, x⟩ hz
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact hB1 s (Ioo_subset_Icc_self hz.1) t hz.2.1 x
    · exact hB2 _ hz
    · exact hB3 _ hz
  have hwzero : EqOn w (fun _ => 0) (dbox T S) := by
    rintro ⟨s, t, x⟩ ⟨hs, ht, -⟩
    change w (s, (t, x)) = 0
    have htI := Ioo_subset_Icc_self ht
    have hmapsS : MapsTo (fun y : HPlane => ((y.1, (t, y.2)) : DSpace)) (Icc 0 S ×ˢ univ)
        (dboxClosed T S) := fun y hy => ⟨hy.1, htI, mem_univ _⟩
    have hin : ContDiff ℝ ∞ (fun y : HPlane => ((y.1, (t, y.2)) : DSpace)) :=
      contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    have hsub : slab S ⊆ Icc 0 S ×ˢ (univ : Set Plane) := slab_subset_closed S
    have hVc : ContinuousOn (atTime w t) (Icc 0 S ×ˢ univ) :=
      hwsm.continuousOn.comp hin.continuous.continuousOn hmapsS
    have hVsm : ContDiffOn ℝ ∞ (atTime w t) (slab S) :=
      hwsm.comp hin.contDiffOn (hmapsS.mono_left hsub)
    have hBsm : ContDiffOn ℝ ∞ (A.atT t) (slab S) :=
      ((ContinuousLinearMap.compL ℝ HPlane DSpace ℝ).flip
        ((ContinuousLinearMap.id ℝ ℝ).prodMap
          (ContinuousLinearMap.inr ℝ ℝ Plane))).contDiff.comp_contDiffOn
        (h.smooth_A.comp hin.contDiffOn (hmapsS.mono_left hsub))
    have hV0 : (fun y => atTime w t (0, y)) = 0 := by
      funext y
      have h1 := hu0 (t, y) ⟨htI, mem_univ y⟩
      change φ (0, (t, y)) - φ (0, (t, y)) - u (0, (t, y)) = 0
      rw [h1]
      ring
    have hgrowth : ExpGrowth S (atTime w t) := by
      refine expGrowth_of_eLpNorm (p := ⊤) le_top
        (hVsm.continuousOn.aestronglyMeasurable (isOpen_slab_path S).measurableSet) ?_
      refine (setLIntegral_mono' measurableSet_Ioo
        (g := fun _ => ENNReal.ofReal (B1 + B2 + B3)) fun σ hσ => ?_).trans_lt ?_
      · have hsl : Continuous fun y : Plane => atTime w t (σ, y) :=
          hVsm.continuousOn.comp_continuous (Continuous.prodMk_right σ)
            fun y => ⟨hσ, mem_univ y⟩
        refine (eLpNorm_le_of_ae_bound (C := B1 + B2 + B3) hsl.aestronglyMeasurable
          (Eventually.of_forall fun y => hwb (σ, (t, y)) ⟨hσ, ht, mem_univ y⟩)).trans ?_
        simp
      · rw [setLIntegral_const, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have htr : HasTrace 1 (atTime w t) 0 := by
      have h1 := hasTrace_of_continuousOn hS 1 hVc
      rwa [hV0] at h1
    have hpar : ∀ y ∈ slab S, parOp (A.atT t) (atTime w t) y = 0 := by
      intro y hy
      have hz : ((y.1, (t, y.2)) : DSpace) ∈ dbox T S := ⟨hy.1, ht, mem_univ _⟩
      have hcov : ∀ {f : DSpace → ℂ}, ContDiffOn ℝ ∞ f (dboxClosed T S) → ∀ j,
          ∀ y' ∈ slab S, covD (A.atT t) (ex j) (atTime f t) y' =
            boxD T S A j f (y'.1, (t, y'.2)) := by
        intro f hf j y' hy'
        have hz' : ((y'.1, (t, y'.2)) : DSpace) ∈ dbox T S := ⟨hy'.1, ht, mem_univ _⟩
        rw [covD_apply, fderiv_atTime hf ht hy', boxD, dBox_eq _ hz']
        rfl
      have h1 : covD (A.atT t) es (atTime w t) y =
          fderiv ℝ w (y.1, (t, y.2)) ds -
            Complex.I * (A (y.1, (t, y.2)) ds : ℂ) * w (y.1, (t, y.2)) := by
        rw [covD_apply, fderiv_atTime hwsm ht hy]
        rfl
      have h2 : covLap (A.atT t) ex (atTime w t) y =
          ∑ j, boxD T S A j (boxD T S A j w) (y.1, (t, y.2)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : covD (A.atT t) (ex j) (atTime w t) =ᶠ[𝓝 y] atTime (boxD T S A j w) t := by
          filter_upwards [(isOpen_slab_path S).mem_nhds hy] with y' hy' using hcov hwsm j y' hy'
        rw [covD_congr_of_eventuallyEq he]
        exact hcov (contDiffOn_boxD hT hS h.smooth_A hwsm j) j y hy
      rw [parOp, h1, h2, hweq _ hz, heatOp]
      ring
    have hmax := parabolic_maximum_principle (hBsm.of_le (WithTop.coe_le_coe.2 le_top))
      (hVsm.of_le (WithTop.coe_le_coe.2 le_top)) hgrowth htr hs x
    have hfin : ‖atTime w t (s, x)‖ₑ ≤ 0 := by
      refine hmax.trans (le_of_eq ?_)
      have h1 : heatL s (fun y => ‖(0 : Plane → ℂ) y‖ₑ) x = 0 :=
        le_antisymm (Heat.heatL_le_of_ae_le hs.1 (Eventually.of_forall fun y => by simp) x)
          zero_le
      have h2 : ∫⁻ σ in Ioo 0 s,
          heatL (s - σ) (fun y => ‖parOp (A.atT t) (atTime w t) (σ, y)‖ₑ) x = 0 := by
        refine le_antisymm ?_ zero_le
        refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ => 0) fun σ hσ => ?_).trans
          (by simp)
        refine Heat.heatL_le_of_ae_le (sub_pos.2 hσ.2) (Eventually.of_forall fun y => ?_) x
        rw [hpar (σ, y) ⟨⟨hσ.1, hσ.2.trans hs.2⟩, mem_univ y⟩]
        simp
      rw [h1, h2, add_zero]
    have := le_antisymm hfin zero_le
    simpa [atTime] using this
  have hwc : EqOn w (fun _ => 0) (dboxClosed T S) :=
    eqOn_dboxClosed hT hS hwsm.continuousOn continuousOn_const hwzero
  refine hu.congr fun z hz => ?_
  have h1 := hwc hz
  simp only [hw, sub_eq_zero] at h1
  exact h1

end Magnetic
