module

public import css_gwp.Magnetic.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Primitives in heat-time of functions which are smooth up to the boundary

If `f(s, x)` is smooth on the closed slab `[0, S] × ℝ²`, then so is `∫₀^s f(r, x) dr`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

public section

namespace Magnetic

/-- The closed slab `[0, S] × ℝ²`. -/
@[expose] def clSlab (S : ℝ) : Set HPlane := Icc 0 S ×ˢ univ

/-- The closed slab is a set of unique differentiability. -/
theorem uniqueDiffOn_clSlab {S : ℝ} (hS : 0 < S) : UniqueDiffOn ℝ (clSlab S) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc hS) uniqueDiffOn_univ

/-- The primitive `∫₀^s f(r, x) dr`. -/
@[expose] noncomputable def heatPrim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : HPlane → F) (z : HPlane) : F :=
  ∫ r in (0 : ℝ)..z.1, f (r, z.2)

/-- The derivative in `x` of a function on the closed slab. -/
@[expose] noncomputable def spaceDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : ℝ)
    (f : HPlane → F) (z : HPlane) : Plane →L[ℝ] F :=
  (fderivWithin ℝ f (clSlab S) z).comp (ContinuousLinearMap.inr ℝ ℝ Plane)

/-- The derivative of the primitive. -/
@[expose] noncomputable def dHeatPrim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : ℝ)
    (f : HPlane → F) (z : HPlane) : HPlane →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight (f z) +
    (heatPrim (spaceDeriv S f) z).comp (ContinuousLinearMap.snd ℝ ℝ Plane)

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : ℝ} {f : HPlane → F}

/-- The derivative in `x` is smooth on the closed slab. -/
theorem contDiffOn_spaceDeriv (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f (clSlab S)) :
    ContDiffOn ℝ ∞ (spaceDeriv S f) (clSlab S) :=
  (hf.fderivWithin (uniqueDiffOn_clSlab hS) (by simp)).clm_comp contDiffOn_const

/-- The partial derivative in `x`, at a point of the closed slab. -/
theorem hasFDerivAt_slice_clSlab (hf : ContDiffOn ℝ ∞ f (clSlab S)) {r : ℝ} (hr : r ∈ Icc 0 S)
    (y : Plane) : HasFDerivAt (fun y => f (r, y)) (spaceDeriv S f (r, y)) y := by
  have hm : (r, y) ∈ clSlab S := ⟨hr, mem_univ _⟩
  have h1 := (hf.differentiableOn (by simp) _ hm).hasFDerivWithinAt
  have h2 := h1.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) r y).hasFDerivWithinAt
    (s := univ) fun w _ => ⟨hr, mem_univ _⟩
  exact hasFDerivWithinAt_univ.1 h2

omit [NormedSpace ℝ F] in
/-- The restriction of a continuous function on the closed slab to a line `x = const` is integrable
in `s`. -/
theorem intervalIntegrable_slice {g : HPlane → F} (hg : ContinuousOn g (clSlab S)) (x : Plane)
    {a b : ℝ} (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) :
    IntervalIntegrable (fun r => g (r, x)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine hg.comp (Continuous.prodMk_left x).continuousOn fun r hr => ⟨?_, mem_univ _⟩
  exact uIcc_subset_Icc ha hb hr

/-- The primitive is differentiable within the closed slab. -/
theorem hasFDerivWithinAt_heatPrim [CompleteSpace F] (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f (clSlab S))
    {z : HPlane} (hz : z ∈ clSlab S) :
    HasFDerivWithinAt (heatPrim f) (dHeatPrim S f z) (clSlab S) z := by
  obtain ⟨s, x⟩ := z
  have hs : s ∈ Icc 0 S := hz.1
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hdc := (contDiffOn_spaceDeriv hS hf).continuousOn
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ w in 𝓝[clSlab S] (s, x), dist (f w) (f (s, x)) < c / 2 :=
    Metric.tendsto_nhds.1 (hf.continuousOn _ hz) _ (half_pos hc)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hK : IsCompact (Icc (0 : ℝ) S ×ˢ closedBall x 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have huc := hK.uniformContinuousOn_of_continuous
    (hdc.mono (prod_mono Subset.rfl (subset_univ _)))
  have hc' : 0 < c / (2 * (S + 1)) := by positivity
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuousOn_iff.1 huc _ hc'
  have hδ : 0 < min (min δ₁ δ₂) 1 := lt_min (lt_min hδ₁ hδ₂) one_pos
  filter_upwards [inter_mem_nhdsWithin (clSlab S) (ball_mem_nhds (s, x) hδ)] with w hw
  obtain ⟨s', x'⟩ := w
  have hs' : s' ∈ Icc 0 S := hw.1.1
  have hd : dist (s', x') (s, x) < min (min δ₁ δ₂) 1 := hw.2
  rw [Prod.dist_eq, max_lt_iff] at hd
  obtain ⟨hds, hdx⟩ := hd
  have hx1 : dist x' x < δ₁ := hdx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hx2 : dist x' x < δ₂ := hdx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hx3 : dist x' x < 1 := hdx.trans_le (min_le_right _ _)
  have hs1 : dist s' s < δ₁ := hds.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hfc := hf.continuousOn
  have hi1 := intervalIntegrable_slice hfc x' h0 hs
  have hi2 := intervalIntegrable_slice hfc x' hs hs'
  have hi3 := intervalIntegrable_slice hfc x h0 hs
  have hi4 := intervalIntegrable_slice hdc x h0 hs
  have hi5 : IntervalIntegrable (fun r => spaceDeriv S f (r, x) (x' - x)) volume 0 s :=
    intervalIntegrable_slice (g := fun z => spaceDeriv S f z (x' - x))
      (hdc.clm_apply continuousOn_const) x h0 hs
  have hid : heatPrim f (s', x') - heatPrim f (s, x) - dHeatPrim S f (s, x) ((s', x') - (s, x)) =
      (∫ r in s..s', (f (r, x') - f (s, x))) +
        ∫ r in (0 : ℝ)..s, (f (r, x') - f (r, x) - spaceDeriv S f (r, x) (x' - x)) := by
    have e1 : dHeatPrim S f (s, x) ((s', x') - (s, x)) =
        (s' - s) • f (s, x) + ∫ r in (0 : ℝ)..s, spaceDeriv S f (r, x) (x' - x) := by
      change (s' - s) • f (s, x) + (∫ r in (0 : ℝ)..s, spaceDeriv S f (r, x)) (x' - x) = _
      rw [ContinuousLinearMap.intervalIntegral_apply hi4]
    rw [e1, intervalIntegral.integral_sub hi2 intervalIntegrable_const,
      intervalIntegral.integral_sub (hi1.sub hi3) hi5, intervalIntegral.integral_sub hi1 hi3,
      intervalIntegral.integral_const]
    have e2 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    simp only [heatPrim]
    rw [← e2]
    abel
  have b1 : ‖∫ r in s..s', (f (r, x') - f (s, x))‖ ≤ c / 2 * |s' - s| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    have hr' : r ∈ uIcc s s' := uIoc_subset_uIcc hr
    have hrI : r ∈ Icc 0 S := uIcc_subset_Icc hs hs' hr'
    have hrs : dist r s < δ₁ := by
      refine lt_of_le_of_lt ?_ hs1
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc hr'
    have hm : (r, x') ∈ ball ((s, x) : HPlane) δ₁ ∩ clSlab S := by
      refine ⟨?_, hrI, mem_univ _⟩
      rw [mem_ball, Prod.dist_eq]
      exact max_lt hrs hx1
    have := h1 hm
    rw [mem_ofPred_eq, dist_eq_norm] at this
    exact this.le
  have b2 : ‖∫ r in (0 : ℝ)..s, (f (r, x') - f (r, x) - spaceDeriv S f (r, x) (x' - x))‖ ≤
      c / 2 * ‖x' - x‖ := by
    have hb : ∀ r ∈ uIoc 0 s, ‖f (r, x') - f (r, x) - spaceDeriv S f (r, x) (x' - x)‖ ≤
        c / (2 * (S + 1)) * ‖x' - x‖ := by
      intro r hr
      have hrI : r ∈ Icc 0 S := uIcc_subset_Icc h0 hs (uIoc_subset_uIcc hr)
      refine (convex_ball x (min δ₂ 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := fun y => f (r, y)) (f' := fun y => spaceDeriv S f (r, y))
        (fun y _ => (hasFDerivAt_slice_clSlab hf hrI y).hasFDerivWithinAt) (fun y hy => ?_)
        (mem_ball_self (lt_min hδ₂ one_pos)) (mem_ball.2 (lt_min hx2 hx3))
      rw [mem_ball] at hy
      have hy1 : (r, y) ∈ Icc (0 : ℝ) S ×ˢ closedBall x 1 :=
        ⟨hrI, mem_closedBall.2 (hy.trans_le (min_le_right _ _)).le⟩
      have hx0 : (r, x) ∈ Icc (0 : ℝ) S ×ˢ closedBall x 1 :=
        ⟨hrI, mem_closedBall_self zero_le_one⟩
      have := h2 _ hy1 _ hx0 (by
        rw [Prod.dist_eq]
        simp only [dist_self]
        exact max_lt hδ₂ (hy.trans_le (min_le_left _ _)))
      rw [dist_eq_norm] at this
      exact this.le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    rw [sub_zero, abs_of_nonneg hs.1]
    have h3 : c / (2 * (S + 1)) * s ≤ c / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : c * s ≤ c * (S + 1) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hc.le
      linarith
    calc c / (2 * (S + 1)) * ‖x' - x‖ * s = c / (2 * (S + 1)) * s * ‖x' - x‖ := by ring
      _ ≤ c / 2 * ‖x' - x‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have n1 : |s' - s| ≤ ‖((s', x') : HPlane) - (s, x)‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le (((s', x') : HPlane) - (s, x))
  have n2 : ‖x' - x‖ ≤ ‖((s', x') : HPlane) - (s, x)‖ :=
    norm_snd_le (((s', x') : HPlane) - (s, x))
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (b1.trans (mul_le_mul_of_nonneg_left n1 (by positivity)))
    (b2.trans (mul_le_mul_of_nonneg_left n2 (by positivity)))).trans (le_of_eq ?_)
  ring

end

private theorem contDiffOn_heatPrim_nat {S : ℝ} (hS : 0 < S) (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : HPlane → F),
      ContDiffOn ℝ ∞ f (clSlab S) → ContDiffOn ℝ n (heatPrim f) (clSlab S) := by
  induction n with
  | zero =>
    intro F _ _ _ f hf
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (hasFDerivWithinAt_heatPrim hS hf hz).continuousWithinAt
  | succ n ih =>
    intro F _ _ _ f hf
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_clSlab hS)]
    refine ⟨fun z hz => (hasFDerivWithinAt_heatPrim hS hf hz).differentiableWithinAt,
      by simp, ?_⟩
    have h1 : ContDiffOn ℝ n (dHeatPrim S f) (clSlab S) := by
      refine ContDiffOn.add ?_ ?_
      · exact contDiffOn_const.smulRight (hf.of_le (by exact_mod_cast le_top))
      · exact (ih _ _ (contDiffOn_spaceDeriv hS hf)).clm_comp contDiffOn_const
    exact h1.congr fun z hz =>
      (hasFDerivWithinAt_heatPrim hS hf hz).fderivWithin (uniqueDiffOn_clSlab hS z hz)

/-- The primitive in heat-time of a function which is smooth on the closed slab is smooth on the
closed slab. -/
theorem contDiffOn_heatPrim {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : ℝ} (hS : 0 < S) {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f (clSlab S)) :
    ContDiffOn ℝ ∞ (heatPrim f) (clSlab S) :=
  contDiffOn_infty.2 fun n => contDiffOn_heatPrim_nat hS n F f hf

end Magnetic
