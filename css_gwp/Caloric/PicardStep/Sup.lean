module

public import css_gwp.Magnetic.Heat.Smoothing
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A local Sobolev inequality on `ℝ²`

A smooth function whose derivatives of order at most two lie in `L^p`, `1 ≤ p ≤ ∞`, is bounded.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

/-- `‖h(0)‖ ≤ ∫ ‖h'‖` for a `C¹` compactly supported `h` on `ℝ`. -/
private lemma enorm_le_lintegral_deriv {h : ℝ → ℂ} (h1 : ContDiff ℝ 1 h)
    (h2 : HasCompactSupport h) : ‖h 0‖ₑ ≤ ∫⁻ t, ‖deriv h t‖ₑ := by
  rw [← HasCompactSupport.integral_Iic_deriv_eq h1 h2 0]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_le_lintegral _ _)

/-- `g(0) = ∫_{a ≤ 0} ∫_{b ≤ 0} ∂_a ∂_b g` for a smooth compactly supported `g` on the plane. -/
private lemma enorm_le_lintegral_mixed {h : Plane → ℂ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) : ‖h 0‖ₑ ≤ ∫⁻ y, ‖iterD e [1, 0] h y‖ₑ := by
  set L : ℝ × ℝ → Plane := fun q => q.1 • e 0 + q.2 • e 1 with hL
  have hLm : MeasurePreserving L volume volume := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 2)).comp
      (volume_preserving_finTwoArrow ℝ).symm
    convert h1 using 1
    funext q
    ext i
    fin_cases i <;> simp [hL, e]
  set h1 : Plane → ℂ := fun y => fderiv ℝ h y (e 0) with hh1
  have h1s : ContDiff ℝ ∞ h1 := (hh.fderiv_right (by exact_mod_cast le_top)).clm_apply
    contDiff_const
  have h1c : HasCompactSupport h1 := hc.fderiv_apply ℝ (e 0)
  have h12 : iterD e [1, 0] h = fun y => fderiv ℝ h1 y (e 1) := rfl
  have h12c : Continuous (iterD e [1, 0] h) := by
    rw [h12]
    exact (h1s.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcl : ∀ v : Plane, ‖v‖ = 1 → Topology.IsClosedEmbedding (fun t : ℝ => t • (v : Plane)) := by
    intro v hv
    exact (isClosedEmbedding_smul_left (by rintro rfl; simp at hv))
  have he : ∀ j, ‖e j‖ = 1 := fun j => by simp [e]
  have hA : ‖h 0‖ₑ ≤ ∫⁻ a : ℝ, ‖h1 (a • e 0)‖ₑ := by
    have hd : ∀ a : ℝ, deriv (fun a : ℝ => h (a • e 0)) a = h1 (a • e 0) := fun a => by
      have := ((hh.differentiable (by simp)) (a • e 0)).hasFDerivAt.comp_hasDerivAt a
        ((hasDerivAt_id a).smul_const (e 0))
      rw [one_smul] at this
      exact this.deriv
    have := enorm_le_lintegral_deriv (h := fun a : ℝ => h (a • e 0))
      ((hh.comp (contDiff_id.smul contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top))
      (hc.comp_isClosedEmbedding (hcl _ (he 0)))
    simpa only [zero_smul, hd] using this
  have hB : ∀ a : ℝ, ‖h1 (a • e 0)‖ₑ ≤ ∫⁻ b : ℝ, ‖iterD e [1, 0] h (L (a, b))‖ₑ := by
    intro a
    have hd : ∀ b : ℝ, deriv (fun b : ℝ => h1 (L (a, b))) b = iterD e [1, 0] h (L (a, b)) := by
      intro b
      have := ((h1s.differentiable (by simp)) (L (a, b))).hasFDerivAt.comp_hasDerivAt b
        (((hasDerivAt_id b).smul_const (e 1)).const_add (a • e 0))
      rw [one_smul] at this
      exact this.deriv
    have := enorm_le_lintegral_deriv (h := fun b : ℝ => h1 (L (a, b)))
      (by
        have hl : ContDiff ℝ ∞ (fun b : ℝ => a • e 0 + b • e 1) := by fun_prop
        exact (h1s.comp hl).of_le (WithTop.coe_le_coe.2 le_top))
      (h1c.comp_isClosedEmbedding
        ((Homeomorph.addLeft (a • e 0)).isClosedEmbedding.comp (hcl _ (he 1))))
    have h0 : L (a, 0) = a • e 0 := by simp [hL]
    simpa only [h0, hd] using this
  refine hA.trans ((lintegral_mono hB).trans_eq ?_)
  have hm : Measurable fun q : ℝ × ℝ => ‖iterD e [1, 0] h (L q)‖ₑ :=
    (h12c.comp (by fun_prop)).eNorm.measurable
  rw [← hLm.lintegral_comp h12c.eNorm.measurable, Measure.volume_eq_prod,
    lintegral_prod _ hm.aemeasurable]

/-- The integral over the ball of radius `2` of a translate is bounded by the `L^p` norm. -/
private lemma lintegral_ball_le {p : ℝ≥0∞} (hp : 1 ≤ p) : ∃ V : ℝ≥0, ∀ (g : Plane → ℂ),
    Continuous g → ∀ x : Plane,
      ∫⁻ y in Metric.closedBall (0 : Plane) 2, ‖g (x + y)‖ₑ ≤ V * eLpNorm g p volume := by
  set μ : Measure Plane := volume.restrict (Metric.closedBall (0 : Plane) 2) with hμ
  have hfin : μ univ ≠ ⊤ := by
    rw [hμ, Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top.ne
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    have : 1 / p.toReal ≤ 1 := by
      rcases eq_or_ne p ⊤ with rfl | hpt
      · simp
      · have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
        rw [div_le_one (by linarith)]
        exact h1
    simpa using this
  set W : ℝ≥0∞ := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) with hW
  have hWt : W ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hexp hfin
  refine ⟨W.toNNReal, fun g hg x => ?_⟩
  have hg' : Continuous fun y => g (x + y) := hg.comp (continuous_const.add continuous_id)
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) hp
    (hg'.aestronglyMeasurable (μ := μ))
  rw [eLpNorm_one_eq_lintegral_eNorm hg'.aestronglyMeasurable] at h1
  rw [ENNReal.coe_toNNReal hWt, mul_comm]
  refine h1.trans (mul_le_mul_left ?_ _)
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
  exact eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
    (measurePreserving_add_left volume x)

/-- **Local Sobolev inequality**: `|f(x)| ≤ C ∑_{|J| ≤ 2} ‖∂_J f‖_{L^p}` for smooth `f`. -/
theorem exists_enorm_le_sum_eLpNorm_iterD {p : ℝ≥0∞} (hp : 1 ≤ p) : ∃ C : ℝ≥0,
    ∀ f : Plane → ℂ, ContDiff ℝ ∞ f → ∀ x,
      ‖f x‖ₑ ≤ C * (eLpNorm f p volume + eLpNorm (iterD e [0] f) p volume +
        eLpNorm (iterD e [1] f) p volume + eLpNorm (iterD e [1, 0] f) p volume) := by
  let χ : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχs : ContDiff ℝ ∞ (χ : Plane → ℝ) := χ.contDiff
  have hχc : HasCompactSupport (χ : Plane → ℝ) := χ.hasCompactSupport
  set c : Plane → ℂ := fun y => ((χ y : ℝ) : ℂ) with hc
  have hcs : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp hχs
  have hcc : HasCompactSupport c := hχc.comp_left (g := fun r : ℝ => (r : ℂ)) rfl
  have hbd : ∀ J : List (Fin 2), ∃ K : ℝ, ∀ y, ‖iterD e J c y‖ ≤ K := by
    intro J
    have hsupp : ∀ J : List (Fin 2), HasCompactSupport (iterD e J c) := by
      intro J
      induction J with
      | nil => exact hcc
      | cons j J ih => exact ih.fderiv_apply ℝ (e j)
    have hcont : Continuous (iterD e J c) :=
      (contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hcs.contDiffOn e J)).continuous
    exact hcont.bounded_above_of_compact_support (hsupp J)
  obtain ⟨K0, hK0⟩ := hbd []
  obtain ⟨K1, hK1⟩ := hbd [0]
  obtain ⟨K2, hK2⟩ := hbd [1]
  obtain ⟨K3, hK3⟩ := hbd [1, 0]
  set K : ℝ≥0 := K0.toNNReal + K1.toNNReal + K2.toNNReal + K3.toNNReal with hK
  obtain ⟨V, hV⟩ := lintegral_ball_le hp
  refine ⟨K * V, fun f hf x => ?_⟩
  set F : Plane → ℂ := fun y => f (x + y) with hF
  have hFs : ContDiff ℝ ∞ F := hf.comp (contDiff_const.add contDiff_id)
  have hFd : ∀ J : List (Fin 2), iterD e J F = fun y => iterD e J f (x + y) := by
    intro J
    induction J with
    | nil => rfl
    | cons j J ih =>
      funext y
      change fderiv ℝ (iterD e J F) y (e j) = fderiv ℝ (iterD e J f) (x + y) (e j)
      rw [ih, fderiv_comp_add_left]
  have hsm : ∀ (g : Plane → ℂ), ContDiff ℝ ∞ g → ∀ J : List (Fin 2),
      ContDiff ℝ ∞ (iterD e J g) := fun g hg J =>
    contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hg.contDiffOn e J)
  have hdiff : ∀ (g : Plane → ℂ), ContDiff ℝ ∞ g → Differentiable ℝ g := fun g hg =>
    hg.differentiable (by simp)
  set h : Plane → ℂ := fun y => c y * F y with hh
  have hhs : ContDiff ℝ ∞ h := hcs.mul hFs
  have hhc : HasCompactSupport h := hcc.mul_right
  have hmul : ∀ (a b : Plane → ℂ), Differentiable ℝ a → Differentiable ℝ b → ∀ (j : Fin 2) y,
      fderiv ℝ (fun z => a z * b z) y (e j) =
        a y * fderiv ℝ b y (e j) + fderiv ℝ a y (e j) * b y := by
    intro a b ha hb j y
    rw [fderiv_fun_mul (ha y) (hb y)]
    simp [mul_comm]
  have h10 : ∀ y, iterD e [1, 0] h y =
      c y * iterD e [1, 0] F y + iterD e [1] c y * iterD e [0] F y +
        (iterD e [0] c y * iterD e [1] F y + iterD e [1, 0] c y * F y) := by
    intro y
    have h0 : iterD e [0] h = fun z => c z * iterD e [0] F z + iterD e [0] c z * F z := by
      funext z
      exact hmul c F (hdiff c hcs) (hdiff F hFs) 0 z
    have d1 : Differentiable ℝ fun z => c z * iterD e [0] F z :=
      (hdiff c hcs).mul (hdiff _ (hsm F hFs _))
    have d2 : Differentiable ℝ fun z => iterD e [0] c z * F z :=
      (hdiff _ (hsm c hcs _)).mul (hdiff F hFs)
    change fderiv ℝ (iterD e [0] h) y (e 1) = _
    rw [h0, fderiv_fun_add (d1 y) (d2 y), _root_.add_apply,
      hmul c _ (hdiff c hcs) (hdiff _ (hsm F hFs _)),
      hmul _ F (hdiff _ (hsm c hcs _)) (hdiff F hFs)]
    rfl
  set G : Plane → ℝ≥0∞ := fun y => ‖iterD e [] f (x + y)‖ₑ + ‖iterD e [0] f (x + y)‖ₑ +
    ‖iterD e [1] f (x + y)‖ₑ + ‖iterD e [1, 0] f (x + y)‖ₑ with hG
  have hle : ∀ y, ‖iterD e [1, 0] h y‖ₑ ≤
      (Metric.closedBall (0 : Plane) 2).indicator (fun y => (K : ℝ≥0∞) * G y) y := by
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : Plane) 2
    · rw [indicator_of_mem hy, h10, hFd, hFd, hFd]
      have hb : ∀ (J : List (Fin 2)) (M : ℝ), (∀ y, ‖iterD e J c y‖ ≤ M) → M.toNNReal ≤ K →
          ‖iterD e J c y‖ₑ ≤ K := by
        intro J M hM hMK
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (hM y)).trans (ENNReal.coe_le_coe.2 hMK)
      have b0 : ‖c y‖ₑ ≤ K := hb [] K0 hK0
        (le_self_add.trans (le_self_add.trans le_self_add))
      have b1 : ‖iterD e [0] c y‖ₑ ≤ K := hb [0] K1 hK1
        ((le_add_self.trans le_self_add).trans le_self_add)
      have b2 : ‖iterD e [1] c y‖ₑ ≤ K := hb [1] K2 hK2 (le_add_self.trans le_self_add)
      have b3 : ‖iterD e [1, 0] c y‖ₑ ≤ K := hb [1, 0] K3 hK3 le_add_self
      refine (eNorm_add_le _ _).trans ((add_le_add (eNorm_add_le _ _) (eNorm_add_le _ _)).trans ?_)
      simp only [eNorm_mul, hG, mul_add]
      have := add_le_add (add_le_add (mul_le_mul_left b0 ‖iterD e [1, 0] f (x + y)‖ₑ)
        (mul_le_mul_left b2 ‖iterD e [0] f (x + y)‖ₑ))
        (add_le_add (mul_le_mul_left b1 ‖iterD e [1] f (x + y)‖ₑ)
          (mul_le_mul_left b3 ‖iterD e [] f (x + y)‖ₑ))
      refine this.trans_eq ?_
      ring
    · have h0 : h =ᶠ[𝓝 y] fun _ => 0 := by
        have hopen : (Metric.closedBall (0 : Plane) 2)ᶜ ∈ 𝓝 y :=
          Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy
        filter_upwards [hopen] with z hz
        have : χ z = 0 := by
          refine χ.zero_of_le_dist ?_
          simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hz
          exact hz.le
        simp [hh, hc, this]
      have h1 : iterD e [0] h =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [h0.fderiv (𝕜 := ℝ)] with z hz
        change fderiv ℝ h z (e 0) = 0
        rw [hz]
        simp
      have h2 : iterD e [1, 0] h y = 0 := by
        change fderiv ℝ (iterD e [0] h) y (e 1) = 0
        rw [h1.fderiv_eq]
        simp
      simp [h2]
  have hx : h 0 = f x := by
    have : χ (0 : Plane) = 1 := χ.one_of_mem_closedBall (by simp [χ])
    simp [hh, hc, hF, this]
  have hcont : ∀ J : List (Fin 2), Continuous fun y => iterD e J f (x + y) := fun J =>
    (hsm f hf J).continuous.comp (continuous_const.add continuous_id)
  rw [← hx]
  refine (enorm_le_lintegral_mixed hhs hhc).trans ((lintegral_mono hle).trans ?_)
  rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  have hm : ∀ J : List (Fin 2), Measurable fun y => ‖iterD e J f (x + y)‖ₑ := fun J =>
    (hcont J).eNorm.measurable
  simp only [hG]
  rw [lintegral_add_right _ (hm _), lintegral_add_right _ (hm _), lintegral_add_right _ (hm _),
    mul_add, mul_add, mul_add]
  exact add_le_add (add_le_add (add_le_add (hV _ (hsm f hf []).continuous x)
    (hV _ (hsm f hf [0]).continuous x)) (hV _ (hsm f hf [1]).continuous x))
    (hV _ (hsm f hf [1, 0]).continuous x)

end Magnetic
