module

public import css_gwp.Magnetic.Analysis.H1DensityAux
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Mollification in `L^p(ℝ²)` (auxiliary file for `SobolevScalar`)

* Passage from real to complex functions: `eLpNorm_complex_ofReal`, `memLp_complex_ofReal`,
  `hasWeakPartial_complex_ofReal`.
* `eLpNorm_mollify_le`: Young's inequality `‖ρ ⋆ f‖_p ≤ ‖f‖_p`, `1 ≤ p < ∞`, for a probability
  density `ρ`; `exists_norm_mollify_le`: `ρ ⋆ f` is bounded.
* `molRho n`: a fixed sequence of mollifiers, with `ρ_n ⋆ f → f` a.e. (`ae_tendsto_mollify`).
* `hasWeakPartial_of_contDiff`: classical derivatives are weak derivatives.

All names live in `Magnetic.SobolevScalar`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Convolution

namespace Magnetic.SobolevScalar

/-! ### Real functions as complex functions -/

/-- A real function with compact support has compact support as a complex function. -/
theorem hasCompactSupport_ofReal {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport fun x => (f x : ℂ) :=
  hf.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero

/-- `‖(u : ℂ)‖_{L^p} = ‖u‖_{L^p}` for real `u`. -/
theorem eLpNorm_complex_ofReal {u : Plane → ℝ} (hu : AEStronglyMeasurable u volume) (p : ℝ≥0∞) :
    eLpNorm (fun x => (u x : ℂ)) p volume = eLpNorm u p volume :=
  eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hu) hu
    (Eventually.of_forall fun x => by simp)

/-- A real function in `L^p` is in `L^p` as a complex function. -/
theorem memLp_complex_ofReal {u : Plane → ℝ} {p : ℝ≥0∞} (hu : MemLp u p volume) :
    MemLp (fun x => (u x : ℂ)) p volume := hu.ofReal

/-- Weak derivatives of a real function are weak derivatives of its complexification. -/
theorem hasWeakPartial_complex_ofReal {u g : Plane → ℝ} {j : Fin 2}
    (h : HasWeakDeriv univ (e j) u g) :
    HasWeakPartial j (fun x => (u x : ℂ)) (fun x => (g x : ℂ)) := by
  obtain ⟨h1, h2, h3⟩ := hasWeakPartial_iff.2 h
  refine ⟨fun x => ?_, fun x => ?_, fun ψ hψ hc => ?_⟩
  · obtain ⟨s, hs, hi⟩ := h1 x
    exact ⟨s, hs, hi.ofReal⟩
  · obtain ⟨s, hs, hi⟩ := h2 x
    exact ⟨s, hs, hi.ofReal⟩
  · have h4 := congrArg (fun r : ℝ => (r : ℂ)) (h3 ψ hψ hc)
    simp only [smul_eq_mul, Complex.ofReal_neg, ← integral_complex_ofReal, Complex.ofReal_mul]
      at h4
    simpa only [Complex.real_smul] using h4

/-! ### Mollification -/

/-- Pointwise Jensen inequality for mollification: `|ρ ⋆ f|^p ≤ ρ ⋆ |f|^p` for a probability
density `ρ` and `1 ≤ p < ∞`. -/
theorem enorm_mollify_rpow_le {ρ : Plane → ℝ} (hρm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hi : Integrable ρ) (h1 : ∫ x, ρ x = 1) {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    {p : ℝ} (hp : 1 ≤ p) (x : Plane) :
    ‖mollify ρ f x‖ₑ ^ p ≤ ∫⁻ y, ENNReal.ofReal (ρ (x - y)) * ‖f y‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  set w : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (ρ (x - y)) with hw
  have hwm : Measurable w := by
    simp only [hw]; fun_prop
  have hw1 : ∫⁻ y, w y = 1 := by
    simp only [hw]
    rw [lintegral_sub_left_eq_self (μ := volume) (fun y => ENNReal.ofReal (ρ y)) x,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0), h1]
    simp
  have : IsProbabilityMeasure (volume.withDensity w) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hw1]⟩
  have hac : volume.withDensity w ≪ (volume : Measure Plane) := withDensity_absolutelyContinuous _ _
  have hf' : AEStronglyMeasurable f (volume.withDensity w) := hf.mono_ac hac
  have h2 : ‖mollify ρ f x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∂(volume.withDensity w) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hwm.aemeasurable hf.eNorm]
    calc ‖mollify ρ f x‖ₑ ≤ ∫⁻ y, ‖ρ (x - y) • f y‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = _ := by
        refine lintegral_congr fun y => ?_
        simp only [eNorm_smul, Pi.mul_apply, hw]
        rw [Real.eNorm_of_nonneg (h0 _)]
  have h3 : (∫⁻ y, ‖f y‖ₑ ∂(volume.withDensity w)) ^ p ≤
      ∫⁻ y, ‖f y‖ₑ ^ p ∂(volume.withDensity w) := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := volume.withDensity w) (f := f) (p := 1)
      (q := ENNReal.ofReal p) (by simpa using hp)
    rw [eLpNorm_one_eq_lintegral_eNorm hf', eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by simpa using hp0) ENNReal.ofReal_ne_top hf', ENNReal.toReal_ofReal hp0.le] at h
    have h4 := ENNReal.rpow_le_rpow h hp0.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at h4
  calc ‖mollify ρ f x‖ₑ ^ p ≤ (∫⁻ y, ‖f y‖ₑ ∂(volume.withDensity w)) ^ p :=
        ENNReal.rpow_le_rpow h2 hp0.le
    _ ≤ _ := h3
    _ = _ := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ hwm.aemeasurable (hf.eNorm.pow_const _)]
        rfl

/-- **Young's inequality** `‖ρ ⋆ f‖_p ≤ ‖f‖_p`, `1 ≤ p < ∞`, for a smooth compactly supported
probability density `ρ`. -/
theorem eLpNorm_mollify_le {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∫ x, ρ x = 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {f : Plane → ℂ} (hf : MemLp f p volume) :
    eLpNorm (mollify ρ f) p volume ≤ eLpNorm f p volume := by
  have hρc : Continuous ρ := hρ.continuous
  have hi : Integrable ρ := hρc.integrable_of_hasCompactSupport hc
  have hmc : Continuous (mollify ρ f) :=
    (mollify_contDiff hρ hc (hf.locallyIntegrable hp)).continuous
  have hfm := hf.aestronglyMeasurable
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hmc.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hfm]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ x, ‖mollify ρ f x‖ₑ ^ p.toReal
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ (x - y)) * ‖f y‖ₑ ^ p.toReal :=
        lintegral_mono fun x => enorm_mollify_rpow_le hρc.measurable h0 hi h1 hfm hp1 x
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (ρ (x - y)) * ‖f y‖ₑ ^ p.toReal := by
        refine lintegral_lintegral_swap ?_
        have h2 : Measurable fun q : Plane × Plane => ENNReal.ofReal (ρ (q.1 - q.2)) :=
          (hρc.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
        exact h2.aemeasurable.mul (hfm.eNorm.pow_const _).comp_snd
    _ = ∫⁻ y, ‖f y‖ₑ ^ p.toReal := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const _ (by fun_prop),
          lintegral_sub_right_eq_self (μ := volume) (fun x => ENNReal.ofReal (ρ x)) y,
          ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0), h1]
        simp

/-- Mollification maps `L^p` to `L^p`, `1 ≤ p < ∞`. -/
theorem memLp_mollify {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∫ x, ρ x = 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {f : Plane → ℂ} (hf : MemLp f p volume) : MemLp (mollify ρ f) p volume :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    ((eLpNorm_mollify_le hρ hc h0 h1 hp hp' hf).trans_lt hf.eLpNorm_lt_top)

/-- The mollification of an `L^p` function, `1 ≤ p < ∞`, is bounded. -/
theorem exists_norm_mollify_le {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∫ x, ρ x = 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {f : Plane → ℂ} (hf : MemLp f p volume) : ∃ K : ℝ, ∀ x, ‖mollify ρ f x‖ ≤ K := by
  have hi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hc
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hp0 : 0 < p.toReal := by linarith
  obtain ⟨M, hM⟩ := hρ.continuous.bounded_above_of_compact_support hc
  have hfin : ∫⁻ y, ‖f y‖ₑ ^ p.toReal < ⊤ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (zero_lt_one.trans_le hp).ne' hp'
      hf.aestronglyMeasurable).1 hf.eLpNorm_lt_top
  set B : ℝ≥0∞ := (ENNReal.ofReal M * ∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (p.toReal)⁻¹ with hB
  have hBt : B ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hfin.ne)).ne
  refine ⟨B.toReal, fun x => ?_⟩
  have h2 : ‖mollify ρ f x‖ₑ ≤ B := by
    rw [hB, ENNReal.le_rpow_inv_iff hp0]
    refine (enorm_mollify_rpow_le hρ.continuous.measurable h0 hi h1 hf.aestronglyMeasurable
      hp1 x).trans ?_
    rw [← lintegral_const_mul'' _ (hf.aestronglyMeasurable.eNorm.pow_const _)]
    refine lintegral_mono fun y => ?_
    gcongr
    exact (le_abs_self _).trans (hM _)
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hBt h2

/-- A fixed sequence of normed mollifiers with radii `1/(n+1)`. -/
noncomputable def molBump (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
    by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) this]; nlinarith⟩

/-- The mollifier `ρ_n`, supported in the ball of radius `1/(n+1)`. -/
noncomputable def molRho (n : ℕ) : Plane → ℝ := (molBump n).normed volume

theorem molRho_contDiff (n : ℕ) : ContDiff ℝ ∞ (molRho n) := (molBump n).contDiff_normed

theorem molRho_hasCompactSupport (n : ℕ) : HasCompactSupport (molRho n) :=
  (molBump n).hasCompactSupport_normed

theorem molRho_nonneg (n : ℕ) (x : Plane) : 0 ≤ molRho n x := (molBump n).nonneg_normed x

theorem integral_molRho (n : ℕ) : ∫ x, molRho n x = 1 := (molBump n).integral_normed

/-- **Lebesgue points**: `ρ_n ⋆ f → f` almost everywhere, for `f ∈ L¹_loc(ℝ²)`. -/
theorem ae_tendsto_mollify {f : Plane → ℂ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, Tendsto (fun n => mollify (molRho n) f x) atTop (𝓝 (f x)) := by
  have h1 : Tendsto (fun n => (molBump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : ∀ᶠ n in atTop, (molBump n).rOut ≤ 2 * (molBump n).rIn := by
    refine Eventually.of_forall fun n => le_of_eq ?_
    simp only [molBump]
    field_simp
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable h1 h2 hf]
    with x hx
  refine hx.congr fun n => ?_
  exact convolution_lsmul_swap (μ := (volume : Measure Plane)) (x := x)


/-- A `C^∞` function has its classical partial derivatives as weak derivatives. -/
theorem hasWeakPartial_of_contDiff {v g : Plane → ℂ} {j : Fin 2} (hv : ContDiff ℝ ∞ v)
    (hg : ∀ x, fderiv ℝ v x (e j) = g x) : HasWeakPartial j v g := by
  have hgc : Continuous g := by
    have h1 := (hv.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e j))
    exact h1.congr hg
  refine ⟨hv.continuous.locallyIntegrable, hgc.locallyIntegrable, fun ψ hψ hc => ?_⟩
  have hψ' : Continuous fun x => fderiv ℝ ψ x (e j) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc' : HasCompactSupport fun x => fderiv ℝ ψ x (e j) := hc.fderiv_apply ℝ (e j)
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure Plane))
    (f := ψ) (g := v) (v := e j)
    ((hψ'.smul hv.continuous).integrable_of_hasCompactSupport hc'.smul_right)
    (by
      simp only [hg]
      exact (hψ.continuous.smul hgc).integrable_of_hasCompactSupport hc.smul_right)
    ((hψ.continuous.smul hv.continuous).integrable_of_hasCompactSupport hc.smul_right)
    (fun x _ => hψ.differentiable (by simp) x) (fun x _ => hv.differentiable (by simp) x)
  simp only [hg] at h
  rw [h, neg_neg]

end Magnetic.SobolevScalar
