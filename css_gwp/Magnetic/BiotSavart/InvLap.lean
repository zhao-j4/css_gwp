module

public import css_gwp.Magnetic.BiotSavart.Kernel
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The integral operator `Δ⁻¹ = (2π)⁻¹ log |·| *` on `ℝ²`

For `f ∈ L¹` with `log (1 + |y|) f ∈ L¹` the integral defining `invLap f` converges absolutely
almost everywhere, its weak derivatives are `gradInvLap k f`, and `Δ (invLap f) = f` in the sense of
distributions.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Real

public section

namespace Magnetic

/-! ### Convolutions against test functions -/

section Convolution

variable {K f w : Plane → ℝ}

private theorem integrable_conv_prod (hKm : Measurable K) (hf : AEStronglyMeasurable f volume)
    (hw : Integrable fun y => w y * |f y|)
    (hK : ∀ ρ : ℝ, ∃ C : ℝ, ∀ y : Plane,
      IntegrableOn (fun x => K (x - y)) (Metric.closedBall 0 ρ) ∧
        ∫ x in Metric.closedBall (0 : Plane) ρ, |K (x - y)| ≤ C * w y) (ρ : ℝ) :
    Integrable (fun p : Plane × Plane => K (p.1 - p.2) * f p.2)
      ((volume.restrict (Metric.closedBall 0 ρ)).prod volume) := by
  obtain ⟨C, hC⟩ := hK ρ
  have hm : AEStronglyMeasurable (fun p : Plane × Plane => K (p.1 - p.2) * f p.2)
      ((volume.restrict (Metric.closedBall 0 ρ)).prod volume) :=
    (hKm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul hf.comp_snd
  refine (integrable_prod_iff' hm).2 ⟨Eventually.of_forall fun y => by exact (hC y).1.mul_const (f y), ?_⟩
  refine (hw.const_mul C).mono' hm.norm.prod_swap.integral_prod_right'
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [norm_mul, Real.norm_eq_abs]
  rw [integral_mul_const, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC y).2 (abs_nonneg _)

variable (hint : ∀ ρ : ℝ, Integrable (fun p : Plane × Plane => K (p.1 - p.2) * f p.2)
  ((volume.restrict (Metric.closedBall 0 ρ)).prod volume))
include hint

private theorem ae_integrable_conv : ∀ᵐ x, Integrable fun y => K (x - y) * f y := by
  have h : ∀ n : ℕ, ∀ᵐ x, x ∈ Metric.closedBall (0 : Plane) n →
      Integrable fun y => K (x - y) * f y := fun n =>
    (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).1 (hint n).prod_right_ae
  filter_upwards [ae_all_iff.2 h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  exact hx n (mem_closedBall_zero_iff.2 hn)

private theorem locallyIntegrable_conv :
    LocallyIntegrable fun x => ∫ y, K (x - y) * f y := by
  rw [locallyIntegrable_iff]
  intro S hS
  obtain ⟨ρ, hρ⟩ := hS.isBounded.subset_closedBall (0 : Plane)
  exact IntegrableOn.mono_set (hint ρ).integral_prod_left hρ

private theorem integrable_test_prod {g : Plane → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    Integrable (fun p : Plane × Plane => g p.1 * (K (p.1 - p.2) * f p.2))
      (volume.prod volume) := by
  obtain ⟨ρ, hρ⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hg
  have h1 : IntegrableOn (fun p : Plane × Plane => g p.1 * (K (p.1 - p.2) * f p.2))
      (Metric.closedBall 0 ρ ×ˢ univ) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact (hint ρ).bdd_mul (hg.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hM p.1)
  refine h1.integrable_of_forall_notMem_eq_zero fun p hp => ?_
  have : g p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hp ⟨hρ h, mem_univ _⟩
  rw [this, zero_mul]

private theorem integrable_test_conv {g : Plane → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    Integrable fun y => f y * ∫ x, g x * K (x - y) := by
  refine (integrable_test_prod hint hg hc).integral_prod_right.congr
    (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

private theorem integral_test_conv {g : Plane → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    ∫ x, g x * ∫ y, K (x - y) * f y = ∫ y, f y * ∫ x, g x * K (x - y) := by
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (integrable_test_prod hint hg hc)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

end Convolution

/-! ### Integration by parts for the Newton kernel -/

private theorem abs_half_log_le {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |2⁻¹ * Real.log (t ^ 2 + ε ^ 2)| ≤ |Real.log t| + 2⁻¹ * Real.log (t ^ 2 + 1) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have h1 : Real.log (t ^ 2 + ε ^ 2) ≤ Real.log (t ^ 2 + 1) :=
    Real.log_le_log (by positivity) (by nlinarith only [hε, hε1])
  have h2 : Real.log (t ^ 2) ≤ Real.log (t ^ 2 + ε ^ 2) :=
    Real.log_le_log ht2 (by nlinarith only [sq_nonneg ε])
  have h3 : Real.log (t ^ 2) = 2 * Real.log t := by
    rw [Real.log_pow]; norm_num
  have h4 : 0 ≤ Real.log (t ^ 2 + 1) := Real.log_nonneg (by linarith)
  have h5 := neg_abs_le (Real.log t)
  have h6 := abs_nonneg (Real.log t)
  rw [abs_le]
  constructor <;> linarith

private theorem integral_fderiv_mul_newtonKernel_zero {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (k : Fin 2) :
    ∫ x, fderiv ℝ η x (e k) * newtonKernel x = -∫ x, η x * newtonGrad k x := by
  set ε : ℕ → ℝ := fun n => 1 / (n + 1) with hε
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    rw [hε]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set G : ℕ → Plane → ℝ := fun n x => (2 * π)⁻¹ * (2⁻¹ * Real.log (‖x‖ ^ 2 + ε n ^ 2)) with hG
  set G' : ℕ → Plane → ℝ := fun n x => (2 * π)⁻¹ * (x k / (‖x‖ ^ 2 + ε n ^ 2)) with hG'
  have hpos : ∀ n (x : Plane), 0 < ‖x‖ ^ 2 + ε n ^ 2 := fun n x => by
    have := hε0 n; positivity
  have hGd : ∀ n x, HasFDerivAt (G n) ((2 * π)⁻¹ • ((2 : ℝ)⁻¹ • ((‖x‖ ^ 2 + ε n ^ 2)⁻¹ •
      (2 • innerSL ℝ x)))) x := by
    intro n x
    exact ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const _).log
      (hpos n x).ne').const_mul _).const_mul _
  have hGe : ∀ n x, fderiv ℝ (G n) x (e k) = G' n x := by
    intro n x
    have hi : innerSL ℝ x (e k) = x k := by
      simp [e, EuclideanSpace.inner_single_right]
    rw [(hGd n x).fderiv]
    simp only [smul_apply, hi, smul_eq_mul, nsmul_eq_mul, hG']
    push_cast
    ring
  have hGc : ∀ n, Continuous (G n) := fun n =>
    continuous_iff_continuousAt.2 fun x => (hGd n x).continuousAt
  have hG'c : ∀ n, Continuous (G' n) := fun n =>
    continuous_const.mul ((PiLp.continuous_apply 2 _ k).div
      ((continuous_norm.pow 2).add continuous_const) fun x => (hpos n x).ne')
  have hdc : Continuous fun x => fderiv ℝ η x (e k) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : HasCompactSupport fun x => fderiv ℝ η x (e k) := hc.fderiv_apply ℝ (e k)
  have hibp : ∀ n, ∫ x, fderiv ℝ η x (e k) * G n x = -∫ x, η x * G' n x := by
    intro n
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e k)
      (f := η) (g := G n)
      ((hdc.mul (hGc n)).integrable_of_hasCompactSupport hds.mul_right)
      (by
        simp only [hGe]
        exact (hη.continuous.mul (hG'c n)).integrable_of_hasCompactSupport hc.mul_right)
      ((hη.continuous.mul (hGc n)).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ => hη.differentiable (by simp) x) (fun x _ => (hGd n x).differentiableAt)
    simp only [hGe] at h
    rw [h, neg_neg]
  have hne : ∀ᵐ x : Plane, x ≠ 0 := by
    rw [ae_iff]; simp
  have h1 : Tendsto (fun n => ∫ x, fderiv ℝ η x (e k) * G n x) atTop
      (𝓝 (∫ x, fderiv ℝ η x (e k) * newtonKernel x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |fderiv ℝ η x (e k)| * |newtonKernel x|
        + |fderiv ℝ η x (e k)| * ((2 * π)⁻¹ * (2⁻¹ * Real.log (‖x‖ ^ 2 + 1))))
      (fun n => (hdc.mul (hGc n)).aestronglyMeasurable) ?_ (fun n => ?_) ?_
    · refine Integrable.add ?_ ?_
      · have := locallyIntegrable_newtonKernel.integrable_smul_left_of_hasCompactSupport hdc hds
        simpa only [smul_eq_mul, abs_mul] using this.abs
      · refine Continuous.integrable_of_hasCompactSupport (hdc.abs.mul ?_)
          (hds.comp_left abs_zero).mul_right
        refine continuous_const.mul (continuous_const.mul ?_)
        exact ((continuous_norm.pow 2).add continuous_const).log fun x => (show ‖x‖ ^ 2 + 1 ≠ 0 by positivity)
    · filter_upwards [hne] with x hx
      rw [Real.norm_eq_abs, abs_mul, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h2 : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
      rw [newtonKernel]
      simp only [hG]
      rw [abs_mul, abs_mul (2 * π)⁻¹ (Real.log ‖x‖), abs_of_nonneg h2, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (abs_half_log_le (norm_pos_iff.2 hx) (hε0 n).le (hε1 n)) h2
    · filter_upwards [hne] with x hx
      refine tendsto_const_nhds.mul ?_
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h3 : newtonKernel x = (2 * π)⁻¹ * (2⁻¹ * Real.log (‖x‖ ^ 2 + 0 ^ 2)) := by
        rw [newtonKernel, zero_pow two_ne_zero, add_zero, Real.log_pow]
        push_cast; ring
      rw [h3]
      refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
      exact (tendsto_const_nhds.add (hεt.pow 2)).log (by positivity)
  have h2 : Tendsto (fun n => ∫ x, η x * G' n x) atTop (𝓝 (∫ x, η x * newtonGrad k x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |η x| * |newtonGrad k x|)
      (fun n => (hη.continuous.mul (hG'c n)).aestronglyMeasurable) ?_ (fun n => ?_) ?_
    · have := (show LocallyIntegrable (newtonGrad k) from
        locallyIntegrable_newtonGrad k).integrable_smul_left_of_hasCompactSupport hη.continuous hc
      simpa only [smul_eq_mul, abs_mul] using this.abs
    · filter_upwards [hne] with x hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [newtonGrad]
      simp only [hG']
      rw [abs_mul, abs_mul (2 * π)⁻¹ (x k / ‖x‖ ^ 2), abs_div, abs_div,
        abs_of_pos (hpos n x), abs_of_nonneg (sq_nonneg ‖x‖)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (le_add_of_nonneg_right (sq_nonneg _))) (abs_nonneg _)
    · filter_upwards [hne] with x hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      refine tendsto_const_nhds.mul ?_
      have h3 : newtonGrad k x = (2 * π)⁻¹ * (x k / (‖x‖ ^ 2 + 0 ^ 2)) := by
        rw [newtonGrad, zero_pow two_ne_zero, add_zero]
      rw [h3]
      refine tendsto_const_nhds.mul (tendsto_const_nhds.div
        (tendsto_const_nhds.add (hεt.pow 2)) ?_)
      rw [zero_pow two_ne_zero, add_zero]
      positivity
  exact tendsto_nhds_unique (h1.congr hibp) h2.neg

private theorem integral_fderiv_mul_newtonKernel {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (k : Fin 2) (y : Plane) :
    ∫ x, fderiv ℝ η x (e k) * newtonKernel (x - y) = -∫ x, η x * newtonGrad k (x - y) := by
  have h := integral_fderiv_mul_newtonKernel_zero (η := fun x => η (x + y))
    (hη.comp (contDiff_id.add contDiff_const)) (hc.comp_homeomorph (Homeomorph.addRight y)) k
  simp only [fderiv_comp_add_right] at h
  rw [← integral_add_right_eq_self _ y,
    ← integral_add_right_eq_self (fun x => η x * newtonGrad k (x - y)) y]
  simpa only [add_sub_cancel_right] using h

/-! ### The inverse Laplacian -/

/-- **`Δ⁻¹` as an integral operator** (paper, Section 2.1): for `f ∈ L¹` with `log (1 + |y|) f ∈ L¹` the integral
`(2π)⁻¹ ∫ log |x - y| f(y) dy` converges absolutely for almost every `x`, its distributional
derivatives are given by the Biot–Savart kernel, and its distributional Laplacian is `f`. -/
theorem invLap_spec {f : Plane → ℝ} (hf : Integrable f)
    (hlog : Integrable fun y => Real.log (1 + ‖y‖) * f y) :
    (∀ᵐ x, Integrable fun y => newtonKernel (x - y) * f y) ∧
      (∀ k, HasWeakDeriv univ (e k) (invLap f) (gradInvLap k f)) ∧
      ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ x, invLap f x * lap e η x = ∫ x, f x * η x := by
  have hK : ∀ ρ : ℝ, Integrable (fun p : Plane × Plane => newtonKernel (p.1 - p.2) * f p.2)
      ((volume.restrict (Metric.closedBall 0 ρ)).prod volume) := by
    refine integrable_conv_prod (w := fun y => 1 + Real.log (1 + ‖y‖)) measurable_newtonKernel
      hf.aestronglyMeasurable ?_ fun ρ => ?_
    · refine (hf.norm.add hlog.norm).congr (Eventually.of_forall fun y => ?_)
      have h0 : 0 ≤ Real.log (1 + ‖y‖) := Real.log_nonneg (by linarith [norm_nonneg y])
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      ring
    · obtain ⟨C, _, hC⟩ := exists_integral_abs_newtonKernel_le ρ
      exact ⟨C, hC⟩
  have hG : ∀ (k : Fin 2) (ρ : ℝ),
      Integrable (fun p : Plane × Plane => newtonGrad k (p.1 - p.2) * f p.2)
        ((volume.restrict (Metric.closedBall 0 ρ)).prod volume) := by
    intro k
    refine integrable_conv_prod (w := fun _ => 1) (measurable_newtonGrad k)
      hf.aestronglyMeasurable ?_ fun ρ => ?_
    · simpa only [one_mul, Real.norm_eq_abs] using hf.norm
    · obtain ⟨C, hC⟩ := exists_integral_abs_newtonGrad_le k ρ
      exact ⟨C, fun y => by rw [mul_one]; exact hC y⟩
  have hweak : ∀ k, HasWeakDeriv univ (e k) (invLap f) (gradInvLap k f) := by
    intro k
    refine ⟨(locallyIntegrable_conv hK).locallyIntegrableOn _,
      (locallyIntegrable_conv (hG k)).locallyIntegrableOn _, fun ψ hψ hψc _ => ?_⟩
    have hdc : Continuous fun x => fderiv ℝ ψ x (e k) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    simp only [smul_eq_mul, invLap, gradInvLap]
    rw [integral_test_conv hK hdc (hψc.fderiv_apply ℝ (e k)),
      integral_test_conv (hG k) hψ.continuous hψc, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [integral_fderiv_mul_newtonKernel hψ hψc k y, mul_neg]
  refine ⟨ae_integrable_conv hK, hweak, fun η hη hc => ?_⟩
  set η' : Fin 2 → Plane → ℝ := fun j x => fderiv ℝ η x (e j) with hη'
  have hη's : ∀ j, ContDiff ℝ ∞ (η' j) := fun j =>
    (hη.fderiv_right (by simp)).clm_apply contDiff_const
  have hη'c : ∀ j, HasCompactSupport (η' j) := fun j => hc.fderiv_apply ℝ (e j)
  have hterm : ∀ j, Integrable fun x => fderiv ℝ (η' j) x (e j) * invLap f x := by
    intro j
    have := (locallyIntegrable_conv hK).integrable_smul_left_of_hasCompactSupport
      (g := fun x => fderiv ℝ (η' j) x (e j))
      (((hη's j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hη'c j).fderiv_apply ℝ (e j))
    simpa only [smul_eq_mul, invLap] using this
  have hstep : ∀ j, ∫ x, fderiv ℝ (η' j) x (e j) * invLap f x
      = -∫ y, f y * ∫ x, η' j x * newtonGrad j (x - y) := by
    intro j
    have h := (hweak j).2.2 (η' j) (hη's j) (hη'c j) (subset_univ _)
    simp only [smul_eq_mul] at h
    rw [h]
    simp only [gradInvLap]
    rw [integral_test_conv (hG j) (hη's j).continuous (hη'c j)]
  have hint : ∀ j, Integrable fun y => f y * ∫ x, η' j x * newtonGrad j (x - y) := fun j =>
    integrable_test_conv (hG j) (hη's j).continuous (hη'c j)
  have hinner : ∀ (j : Fin 2) (y : Plane), Integrable fun x => η' j x * newtonGrad j (x - y) := by
    intro j y
    have := (show LocallyIntegrable (newtonGrad j) from
      locallyIntegrable_newtonGrad j).integrable_smul_left_of_hasCompactSupport
      (g := fun x => η' j (x + y)) ((hη's j).continuous.comp (continuous_add_const y))
      ((hη'c j).comp_homeomorph (Homeomorph.addRight y))
    simpa only [smul_eq_mul, sub_add_cancel] using this.comp_sub_right y
  have hlap : ∀ x, invLap f x * lap e η x = fderiv ℝ (η' 0) x (e 0) * invLap f x
      + fderiv ℝ (η' 1) x (e 1) * invLap f x := by
    intro x
    rw [lap, Fin.sum_univ_two]
    simp only [hη']
    ring
  simp_rw [hlap]
  rw [integral_add (hterm 0) (hterm 1), hstep 0, hstep 1, ← neg_add,
    ← integral_add (hint 0) (hint 1), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← mul_add, ← integral_add (hinner 0 y) (hinner 1 y)]
  simp only [hη']
  rw [integral_fderiv_mul_newtonGrad hη hc y]
  ring

end Magnetic
