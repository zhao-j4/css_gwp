module

public import css_gwp.Paradifferential.Box.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smoothness of primitives in heat-time, up to the boundary

If `f` is smooth on `[0, S] × Y`, with `Y` closed and convex, then so is
`(s, y) ↦ ∫_s^S f(r, y) dr`.
-/

open MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : ℝ} {Y : Set HPlane}

/-- The derivative in the second variable of a function on `[0, S] × Y`. -/
private noncomputable def dsnd (S : ℝ) (Y : Set HPlane) (f : ℝ × HPlane → F) (z : ℝ × HPlane) :
    HPlane →L[ℝ] F :=
  (fderivWithin ℝ f (Icc 0 S ×ˢ Y) z).comp (ContinuousLinearMap.inr ℝ ℝ HPlane)

private theorem contDiffOn_dsnd (hS : 0 < S) (hY : UniqueDiffOn ℝ Y) {f : ℝ × HPlane → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 S ×ˢ Y)) : ContDiffOn ℝ ∞ (dsnd S Y f) (Icc 0 S ×ˢ Y) :=
  (hf.fderivWithin (UniqueDiffOn.prod (uniqueDiffOn_Icc hS) hY) (by simp)).clm_comp contDiffOn_const

private theorem hasFDerivWithinAt_dsnd {f : ℝ × HPlane → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 S ×ˢ Y)) {r : ℝ} (hr : r ∈ Icc 0 S) {y : HPlane} (hy : y ∈ Y) :
    HasFDerivWithinAt (fun w => f (r, w)) (dsnd S Y f (r, y)) Y y := by
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (Icc 0 S ×ˢ Y) (r, y)) (Icc 0 S ×ˢ Y) (r, y) :=
    (hf.differentiableOn (by simp) _ ⟨hr, hy⟩).hasFDerivWithinAt
  exact h1.comp y (hasFDerivAt_prodMk_right r y).hasFDerivWithinAt fun w hw => ⟨hr, hw⟩

omit [NormedSpace ℝ F] in
private theorem intervalIntegrable_slice {f : ℝ × HPlane → F}
    (hf : ContinuousOn f (Icc 0 S ×ˢ Y)) {y : HPlane} (hy : y ∈ Y) {a b : ℝ} (ha : a ∈ Icc 0 S)
    (hb : b ∈ Icc 0 S) : IntervalIntegrable (fun r => f (r, y)) volume a b :=
  ((hf.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hr => ⟨hr, hy⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- The part of the increment which comes from the second variable. -/
private theorem isLittleO_snd (hS : 0 < S) (hY : UniqueDiffOn ℝ Y) (hYc : Convex ℝ Y)
    (hYcl : IsClosed Y) {f : ℝ × HPlane → F} (hf : ContDiffOn ℝ ∞ f (Icc 0 S ×ˢ Y))
    {s : ℝ} (hs : s ∈ Icc 0 S) {y : HPlane} (hy : y ∈ Y) :
    (fun z : ℝ × HPlane => ∫ r in s..S,
        (f (r, z.2) - f (r, y) - dsnd S Y f (r, y) (z.2 - y)))
      =o[𝓝[Icc 0 S ×ˢ Y] (s, y)] fun z => z - (s, y) := by
  refine isLittleO_iff.2 fun c hc => ?_
  have hc' : 0 < c / (S + 1) := div_pos hc (by linarith)
  set K : Set (ℝ × HPlane) := Icc 0 S ×ˢ (Metric.closedBall y 1 ∩ Y) with hK
  have hKc : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall y 1).inter_right hYcl)
  have hcont : ContinuousOn (dsnd S Y f) K :=
    (contDiffOn_dsnd hS hY hf).continuousOn.mono (prod_mono Subset.rfl inter_subset_right)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff_le.1
    (hKc.uniformContinuousOn_of_continuous hcont) _ hc'
  have hev : ∀ᶠ z in 𝓝[Icc 0 S ×ˢ Y] (s, y), z ∈ Icc 0 S ×ˢ Y ∧ ‖z.2 - y‖ ≤ min δ 1 := by
    refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
    have h : ContinuousAt (fun z : ℝ × HPlane => ‖z.2 - y‖) (s, y) := by fun_prop
    refine h.eventually (Iic_mem_nhds ?_)
    simpa using lt_min hδ one_pos
  filter_upwards [hev] with z hz
  obtain ⟨⟨hz1, hz2⟩, hzn⟩ := hz
  have hbound : ∀ r ∈ uIoc s S,
      ‖f (r, z.2) - f (r, y) - dsnd S Y f (r, y) (z.2 - y)‖ ≤ c / (S + 1) * ‖z.2 - y‖ := by
    intro r hr
    have hr' : r ∈ Icc 0 S :=
      uIcc_subset_Icc hs (right_mem_Icc.2 hS.le) (uIoc_subset_uIcc hr)
    set B : Set HPlane := Metric.closedBall y ‖z.2 - y‖ ∩ Y with hB
    have hBc : Convex ℝ B := (convex_closedBall _ _).inter hYc
    have hyB : y ∈ B := ⟨Metric.mem_closedBall_self (norm_nonneg _), hy⟩
    have hzB : z.2 ∈ B := ⟨by rw [Metric.mem_closedBall, dist_eq_norm], hz2⟩
    refine hBc.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun w => f (r, w))
      (f' := fun w => dsnd S Y f (r, w)) (φ := dsnd S Y f (r, y))
      (fun w (hw : w ∈ B) => (hasFDerivWithinAt_dsnd hf hr' hw.2).mono inter_subset_right)
      (fun w (hw : w ∈ B) => ?_) hyB hzB
    have hw1 : ‖w - y‖ ≤ ‖z.2 - y‖ := by
      rw [← dist_eq_norm]
      exact hw.1
    have hwK : (r, w) ∈ K := ⟨hr', Metric.mem_closedBall.2
      ((dist_eq_norm w y).le.trans (hw1.trans (hzn.trans (min_le_right _ _)))), hw.2⟩
    have hyK : (r, y) ∈ K := ⟨hr', Metric.mem_closedBall_self zero_le_one, hy⟩
    rw [← dist_eq_norm]
    refine huc _ hwK _ hyK ?_
    rw [Prod.dist_eq, dist_self, dist_eq_norm w y]
    exact max_le hδ.le (hw1.trans (hzn.trans (min_le_left _ _)))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  have h1 : |S - s| ≤ S + 1 := by
    rw [abs_of_nonneg (by linarith [hs.2])]
    linarith [hs.1]
  have h2 : ‖z.2 - y‖ ≤ ‖z - (s, y)‖ := norm_snd_le (z - (s, y))
  calc c / (S + 1) * ‖z.2 - y‖ * |S - s|
      ≤ c / (S + 1) * ‖z - (s, y)‖ * (S + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hc'.le) h1 (abs_nonneg _)
          (mul_nonneg hc'.le (norm_nonneg _))
    _ = c * ‖z - (s, y)‖ := by
        have : S + 1 ≠ 0 := by linarith
        field_simp

/-- The derivative of the primitive, up to the boundary. -/
private theorem hasFDerivWithinAt_primS [CompleteSpace F] (hS : 0 < S) (hY : UniqueDiffOn ℝ Y)
    (hYc : Convex ℝ Y) (hYcl : IsClosed Y) {f : ℝ × HPlane → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 S ×ˢ Y)) {z₀ : ℝ × HPlane} (hz₀ : z₀ ∈ Icc 0 S ×ˢ Y) :
    HasFDerivWithinAt (fun z : ℝ × HPlane => ∫ r in z.1..S, f (r, z.2))
      ((ContinuousLinearMap.fst ℝ ℝ HPlane).smulRight (-f z₀) +
        (∫ r in z₀.1..S, dsnd S Y f (r, z₀.2)).comp (ContinuousLinearMap.snd ℝ ℝ HPlane))
      (Icc 0 S ×ˢ Y) z₀ := by
  obtain ⟨s, y⟩ := z₀
  obtain ⟨hs, hy⟩ := hz₀
  have hSm : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have hfc := hf.continuousOn
  have hDc := (contDiffOn_dsnd hS hY hf).continuousOn
  have hDi : IntervalIntegrable (fun r => dsnd S Y f (r, y)) volume s S :=
    intervalIntegrable_slice hDc hy hs hSm
  refine HasFDerivWithinAt.of_isLittleO ?_
  have h1 : (fun z : ℝ × HPlane => (∫ r in z.1..s, f (r, z.2)) - (s - z.1) • f (s, y))
      =o[𝓝[Icc 0 S ×ˢ Y] (s, y)] fun z => z - (s, y) := by
    refine isLittleO_iff.2 fun c hc => ?_
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hfc (s, y) ⟨hs, hy⟩) c hc
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (s, y) hδ)] with z hz hzδ
    obtain ⟨hz1, hz2⟩ := hz
    rw [← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub (intervalIntegrable_slice hfc hz2 hz1 hs)
        intervalIntegrable_const]
    have hb : ∀ r ∈ uIoc z.1 s, ‖f (r, z.2) - f (s, y)‖ ≤ c := by
      intro r hr
      have hr' := uIoc_subset_uIcc hr
      rw [← dist_eq_norm]
      refine (h (x := (r, z.2)) ⟨uIcc_subset_Icc hz1 hs hr', hz2⟩ ?_).le
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hzδ
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hzδ.2⟩
      refine lt_of_le_of_lt ?_ hzδ.1
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm r, abs_sub_comm z.1]
      exact abs_sub_right_of_mem_uIcc hr'
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h2 : ‖z.1 - s‖ ≤ ‖z - (s, y)‖ := norm_fst_le (z - (s, y))
    rwa [Real.norm_eq_abs, abs_sub_comm] at h2
  refine (h1.add (isLittleO_snd hS hY hYc hYcl hf hs hy)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨hz1, hz2⟩ := hz
  have i1 : IntervalIntegrable (fun r => f (r, z.2)) volume s S :=
    intervalIntegrable_slice hfc hz2 hs hSm
  have i2 : IntervalIntegrable (fun r => f (r, y)) volume s S :=
    intervalIntegrable_slice hfc hy hs hSm
  have i4 : IntervalIntegrable (fun r => dsnd S Y f (r, y) (z.2 - y)) volume s S :=
    intervalIntegrable_slice (f := fun w => dsnd S Y f w (z.2 - y))
      (hDc.clm_apply continuousOn_const) hy hs hSm
  have e1 : (∫ r in z.1..s, f (r, z.2)) + (∫ r in s..S, f (r, z.2)) = ∫ r in z.1..S, f (r, z.2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_slice hfc hz2 hz1 hs) (intervalIntegrable_slice hfc hz2 hs hSm)
  change (∫ r in z.1..s, f (r, z.2)) - (s - z.1) • f (s, y) + (∫ r in s..S,
      (f (r, z.2) - f (r, y) - dsnd S Y f (r, y) (z.2 - y))) =
    (∫ r in z.1..S, f (r, z.2)) - (∫ r in s..S, f (r, y)) -
      ((z.1 - s) • (-f (s, y)) + (∫ r in s..S, dsnd S Y f (r, y)) (z.2 - y))
  rw [intervalIntegral.integral_sub (i1.sub i2) i4, intervalIntegral.integral_sub i1 i2,
    ← ContinuousLinearMap.intervalIntegral_apply hDi, ← e1, smul_neg, ← neg_smul, neg_sub]
  abel

private theorem contDiffOn_primS_nat.{u} (hS : 0 < S) (hY : UniqueDiffOn ℝ Y) (hYc : Convex ℝ Y)
    (hYcl : IsClosed Y) (n : ℕ) : ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℝ × HPlane → F), ContDiffOn ℝ ∞ f (Icc 0 S ×ˢ Y) →
    ContDiffOn ℝ n (fun z : ℝ × HPlane => ∫ r in z.1..S, f (r, z.2)) (Icc 0 S ×ˢ Y) := by
  induction n with
  | zero =>
    intro F _ _ _ f hf
    exact contDiffOn_zero.2 fun z hz =>
      (hasFDerivWithinAt_primS hS hY hYc hYcl hf hz).continuousWithinAt
  | succ n ih =>
    intro F _ _ _ f hf
    have hu : UniqueDiffOn ℝ (Icc 0 S ×ˢ Y) :=
      UniqueDiffOn.prod (uniqueDiffOn_Icc hS) hY
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hu]
    refine ⟨fun z hz => (hasFDerivWithinAt_primS hS hY hYc hYcl hf hz).differentiableWithinAt,
      fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    have h1 := ih (HPlane →L[ℝ] F) _ (contDiffOn_dsnd hS hY hf)
    have h2 : ContDiffOn ℝ n (fun z => (ContinuousLinearMap.fst ℝ ℝ HPlane).smulRight (-f z) +
        (∫ r in z.1..S, dsnd S Y f (r, z.2)).comp (ContinuousLinearMap.snd ℝ ℝ HPlane))
        (Icc 0 S ×ˢ Y) :=
      (contDiffOn_const.smulRight (hf.of_le (WithTop.coe_le_coe.2 le_top)).neg).add
        (h1.clm_comp contDiffOn_const)
    exact h2.congr fun z hz =>
      (hasFDerivWithinAt_primS hS hY hYc hYcl hf hz).fderivWithin (hu z hz)

/-- The primitive in `s`, from `s` to `S`, of a smooth function on `[0, S] × Y`, where `Y` is
closed, convex and has unique derivatives, is smooth up to the boundary. -/
theorem contDiffOn_intervalIntegral_snd [CompleteSpace F] (hS : 0 < S) (hY : UniqueDiffOn ℝ Y)
    (hYc : Convex ℝ Y) (hYcl : IsClosed Y) {f : ℝ × HPlane → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 S ×ˢ Y)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × HPlane => ∫ r in z.1..S, f (r, z.2)) (Icc 0 S ×ˢ Y) :=
  contDiffOn_infty.2 fun n => contDiffOn_primS_nat hS hY hYc hYcl n F f hf

/-- On the interior the derivative of the primitive is `-f` in the direction of `s`, and the
primitive of the derivative in the other directions. -/
theorem fderiv_intervalIntegral_snd [CompleteSpace F] (hS : 0 < S) (hY : UniqueDiffOn ℝ Y)
    (hYc : Convex ℝ Y) (hYcl : IsClosed Y) {f : ℝ × HPlane → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 S ×ˢ Y)) {z : ℝ × HPlane} (hz : Icc 0 S ×ˢ Y ∈ 𝓝 z)
    (v : ℝ × HPlane) :
    fderiv ℝ (fun z : ℝ × HPlane => ∫ r in z.1..S, f (r, z.2)) z v =
      v.1 • (-f z) + ∫ r in z.1..S, fderivWithin ℝ f (Icc 0 S ×ˢ Y) (r, z.2) (0, v.2) := by
  have hz' : z ∈ Icc 0 S ×ˢ Y := mem_of_mem_nhds hz
  rw [((hasFDerivWithinAt_primS hS hY hYc hYcl hf hz').hasFDerivAt hz).fderiv]
  have hi : IntervalIntegrable (fun r => dsnd S Y f (r, z.2)) volume z.1 S :=
    intervalIntegrable_slice (contDiffOn_dsnd hS hY hf).continuousOn hz'.2 hz'.1
      (right_mem_Icc.2 hS.le)
  change v.1 • (-f z) + (∫ r in z.1..S, dsnd S Y f (r, z.2)) v.2 = _
  rw [ContinuousLinearMap.intervalIntegral_apply hi]
  rfl

end Magnetic
