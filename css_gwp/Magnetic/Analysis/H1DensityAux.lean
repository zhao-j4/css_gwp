module

public import css_gwp.Magnetic.Analysis.WeakPartial
import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Mollification on `ℝ²` and weak derivatives (auxiliary file for `H1Density`)

`mollify ρ f x = ∫ ρ(x - y) f(y) dy`. Public lemmas:

* `mollify_contDiff`: `ρ ⋆ f` is smooth for `ρ` smooth compactly supported, `f ∈ L¹_loc`;
* `fderiv_mollify_apply_e`: `∂_j (ρ ⋆ f) = ρ ⋆ g` when `g = ∂_j f` weakly (`HasWeakPartial`);
* `eLpNorm_two_mollify_le`: Young's inequality `‖ρ ⋆ f‖₂ ≤ ‖f‖₂` for a probability kernel `ρ`;
* `tendsto_eLpNorm_two_mollify_sub`: `ρ_ε ⋆ f → f` in `L²` (`ρ_ε` normed bumps, radius `→ 0`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Convolution

namespace Magnetic

/-- Mollification `(ρ ⋆ f)(x) = ∫ ρ(x - y) f(y) dy` on `ℝ²`. -/
noncomputable def mollify (ρ : Plane → ℝ) (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ y, ρ (x - y) • f y

private lemma mollify_eq_convolution (ρ : Plane → ℝ) (f : Plane → ℂ) :
    mollify ρ f = (ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ), volume] f : Plane → ℂ) := by
  funext x
  exact (convolution_lsmul_swap (μ := (volume : Measure Plane)) (x := x)).symm

/-- `ρ ⋆ f` is smooth if `ρ` is smooth with compact support and `f` is locally integrable. -/
theorem mollify_contDiff {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {f : Plane → ℂ} (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (mollify ρ f) := by
  rw [mollify_eq_convolution]
  exact hc.contDiff_convolution_left _ hρ hf

/-- The classical derivative of `ρ ⋆ f` in the direction `e j` is `ρ ⋆ g`, when `g = ∂_j f` weakly.
This is the commutation of mollification with weak differentiation. -/
theorem fderiv_mollify_apply_e {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {f g : Plane → ℂ} {j : Fin 2} (hw : HasWeakPartial j f g) (x : Plane) :
    fderiv ℝ (mollify ρ f) x (e j) = mollify ρ g x := by
  set L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hL
  have h1 : HasFDerivAt (mollify ρ f)
      ((fderiv ℝ ρ ⋆[L.precompL Plane, volume] f) x) x := by
    rw [mollify_eq_convolution]
    exact hc.hasFDerivAt_convolution_left L (hρ.of_le (by simp)) hw.1 x
  have hex := (hc.fderiv ℝ).convolutionExists_left (L.precompL Plane)
    (hρ.continuous_fderiv (by simp)) hw.1 x
  rw [h1.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
  simp only [ContinuousLinearMap.precompL_apply, hL, ContinuousLinearMap.lsmul_apply]
  -- substitute `t = x - y`
  have h2 : ∫ t, fderiv ℝ ρ t (e j) • f (x - t) = ∫ y, fderiv ℝ ρ (x - y) (e j) • f y := by
    rw [← integral_sub_left_eq_self (fun y => fderiv ℝ ρ (x - y) (e j) • f y) volume x]
    simp only [sub_sub_cancel]
  rw [h2]
  have hψ : ContDiff ℝ ∞ (fun y => ρ (x - y)) := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport (fun y => ρ (x - y)) :=
    hc.comp_homeomorph (Homeomorph.subLeft x)
  have hd : ∀ y, fderiv ℝ (fun y => ρ (x - y)) y (e j) = -fderiv ℝ ρ (x - y) (e j) := by
    intro y
    have : HasFDerivAt (fun y => ρ (x - y)) _ y :=
      ((hρ.differentiable (by simp)).differentiableAt (x := x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_sub x)
    rw [this.fderiv]
    simp
  have h3 := hw.2.2 _ hψ hψc
  simp only [hd, neg_smul, integral_neg] at h3
  rw [neg_inj] at h3
  rw [h3]
  rfl

private lemma eLpNorm_two_eq {F : Type*} [NormedAddCommGroup F] (f : Plane → F) (μ : Measure Plane)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp

private lemma sq_le_of_eLpNorm_one_le {F : Type*} [NormedAddCommGroup F] (f : Plane → F)
    (ν : Measure Plane) [IsProbabilityMeasure ν] (hf : AEStronglyMeasurable f ν) :
    (∫⁻ x, ‖f x‖ₑ ∂ν) ^ (2 : ℝ) ≤ ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν := by
  have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := f) (p := 1) (q := 2) (by norm_num)
    |> fun h => h
  rw [eLpNorm_one_eq_lintegral_eNorm hf, eLpNorm_two_eq f ν hf] at h
  have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at h2

private lemma enorm_mollify_sq_le {ρ : Plane → ℝ} (hρm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hi : Integrable ρ) (h1 : ∫ x, ρ x = 1) {f : Plane → ℂ} (hf : Measurable f) (x : Plane) :
    ‖mollify ρ f x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ y, ENNReal.ofReal (ρ (x - y)) * ‖f y‖ₑ ^ (2 : ℝ) := by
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
  have h2 : ‖mollify ρ f x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∂(volume.withDensity w) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hwm hf.eNorm]
    calc ‖mollify ρ f x‖ₑ ≤ ∫⁻ y, ‖ρ (x - y) • f y‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = _ := by
        refine lintegral_congr fun y => ?_
        simp only [eNorm_smul, Pi.mul_apply, hw]
        rw [Real.eNorm_of_nonneg (h0 _)]
  have h3 := sq_le_of_eLpNorm_one_le f (volume.withDensity w) hf.aestronglyMeasurable
  calc ‖mollify ρ f x‖ₑ ^ (2 : ℝ) ≤ (∫⁻ y, ‖f y‖ₑ ∂(volume.withDensity w)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h2 (by norm_num)
    _ ≤ _ := h3
    _ = _ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hwm (hf.eNorm.pow_const _)]
        rfl

/-- **Young's inequality** `‖ρ ⋆ f‖₂ ≤ ‖f‖₂` for a nonnegative smooth compactly supported kernel `ρ`
with `∫ ρ = 1`. -/
theorem eLpNorm_two_mollify_le {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∫ x, ρ x = 1) {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (mollify ρ f) 2 volume ≤ eLpNorm f 2 volume := by
  have hρc : Continuous ρ := hρ.continuous
  have hi : Integrable ρ := hρc.integrable_of_hasCompactSupport hc
  have hmc : Continuous (mollify ρ f) :=
    (mollify_contDiff hρ hc (hf.locallyIntegrable (by norm_num))).continuous
  set f' := hf.aestronglyMeasurable.mk f with hf'
  have hfm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hmol : mollify ρ f = mollify ρ f' := by
    funext x
    exact integral_congr_ae (hae.mono fun y hy => by simp [hy])
  rw [eLpNorm_congr_ae hae, eLpNorm_two_eq _ _ hmc.aestronglyMeasurable,
    eLpNorm_two_eq _ _ hfm.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [hmol]
  calc ∫⁻ x, ‖mollify ρ f' x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ (x - y)) * ‖f' y‖ₑ ^ (2 : ℝ) :=
        lintegral_mono fun x => enorm_mollify_sq_le hρc.measurable h0 hi h1 hfm x
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (ρ (x - y)) * ‖f' y‖ₑ ^ (2 : ℝ) := by
        refine lintegral_lintegral_swap ?_
        refine Measurable.aemeasurable ?_
        have : Measurable fun p : Plane × Plane => ρ (p.1 - p.2) :=
          hρc.measurable.comp (measurable_fst.sub measurable_snd)
        fun_prop
    _ = ∫⁻ y, ‖f' y‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const _ (by fun_prop),
          lintegral_sub_right_eq_self (μ := volume) (fun x => ENNReal.ofReal (ρ x)) y,
          ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0), h1]
        simp

private lemma exists_real_ofReal_le {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
  rcases eq_or_ne ε ⊤ with rfl | h
  · exact ⟨1, one_pos, le_top⟩
  · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, by rw [ENNReal.ofReal_toReal h]⟩

/-- Mollification converges to `φ` in `L²` for continuous compactly supported `φ`. -/
private lemma exists_radius_mollify_sub_cont {φ : Plane → ℂ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ b : ContDiffBump (0 : Plane), b.rOut ≤ r →
      eLpNorm (mollify (b.normed volume) φ - φ) 2 volume ≤ ENNReal.ofReal ε := by
  set K : Set Plane := cthickening 1 (tsupport φ) with hK
  have hKc : IsCompact K := hc.cthickening
  set M : ℝ := ((volume K) ^ (1 / (2 : ℝ)) : ℝ≥0∞).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hMfin : (volume K) ^ (1 / (2 : ℝ)) ≠ ⊤ := by
    have := hKc.measure_lt_top (μ := (volume : Measure Plane))
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) this.ne).ne
  set η : ℝ := ε / (M + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨r₀, hr₀, hr⟩ := Metric.uniformContinuous_iff.1
    (hc.uniformContinuous_of_continuous hφ) η hη0
  refine ⟨min r₀ 1, lt_min hr₀ one_pos, fun b hb => ?_⟩
  have hb1 : b.rOut ≤ r₀ := hb.trans (min_le_left _ _)
  have hb2 : b.rOut ≤ 1 := hb.trans (min_le_right _ _)
  have hlt : ∀ x, dist ((b.normed volume ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ),
      volume] φ : Plane → ℂ) x) (φ x) ≤ η := fun x =>
    b.dist_normed_convolution_le hφ.aestronglyMeasurable fun y hy =>
      (hr (by simpa [dist_comm] using lt_of_lt_of_le (mem_ball.1 hy) hb1)).le
  have hmc : ∀ x, dist (mollify (b.normed volume) φ x) (φ x) ≤ η := by
    intro x; rw [mollify_eq_convolution]; exact hlt x
  have hs1 : (mollify (b.normed volume) φ).support ⊆ K := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y, b.normed volume (x - y) • φ y ≠ 0 := by
      by_contra hcon
      have hcon' : ∀ y, b.normed volume (x - y) • φ y = 0 := fun y =>
        by_contra fun h => hcon ⟨y, h⟩
      exact hx (by simp only [mollify, hcon', integral_zero])
    have hy1 : x - y ∈ ball (0 : Plane) b.rOut := by
      rw [← b.support_normed_eq (μ := volume)]
      exact fun h => hy (by simp [h])
    have hy2 : y ∈ tsupport φ := subset_tsupport _ (fun h => hy (by simp [h]))
    refine mem_cthickening_of_dist_le x y 1 _ hy2 ?_
    rw [dist_eq_norm]
    have := mem_ball_zero_iff.1 hy1
    linarith
  have hs2 : φ.support ⊆ K := (subset_tsupport φ).trans (self_subset_cthickening _)
  have hmeas : AEStronglyMeasurable (mollify (b.normed volume) φ - φ) volume := by
    have : Continuous (mollify (b.normed volume) φ) :=
      (mollify_contDiff b.contDiff_normed b.hasCompactSupport_normed
        (hφ.locallyIntegrable)).continuous
    exact (this.sub hφ).aestronglyMeasurable
  have := eLpNorm_sub_le_of_dist_bdd (volume : Measure Plane) (p := 2) (by norm_num)
    hKc.measurableSet.nullMeasurableSet hη0.le hmeas hmc hs1 hs2
  refine this.trans ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2]
  rw [← ENNReal.ofReal_toReal hMfin, ← ENNReal.ofReal_mul hη0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hη]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

private lemma mollify_sub {ρ : Plane → ℝ} (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    {f g : Plane → ℂ} (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    mollify ρ (f - g) = mollify ρ f - mollify ρ g := by
  funext x
  have hψ : Continuous fun y => ρ (x - y) := hρ.comp (continuous_const.sub continuous_id)
  have hψc : HasCompactSupport fun y => ρ (x - y) := hc.comp_homeomorph (Homeomorph.subLeft x)
  simp only [mollify, Pi.sub_apply, smul_sub]
  exact integral_sub (hf.integrable_smul_left_of_hasCompactSupport hψ hψc)
    (hg.integrable_smul_left_of_hasCompactSupport hψ hψc)

/-- **Mollifiers converge in `L²`**: if `f ∈ L²` and `b i` are bump functions with radius `→ 0`,
then `‖(b i).normed ⋆ f - f‖₂ → 0`. -/
theorem tendsto_eLpNorm_two_mollify_sub {ι : Type*} {l : Filter ι}
    {b : ι → ContDiffBump (0 : Plane)} (hb : Tendsto (fun i => (b i).rOut) l (𝓝 0))
    {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    Tendsto (fun i => eLpNorm (mollify ((b i).normed volume) f - f) 2 volume) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_real_ofReal_le hε
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨φ, hφc, hfφ, hφcont, hφmem⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (p := 2) (by norm_num) (ε := ENNReal.ofReal (δ / 4)) (by simpa using hδ4)
  obtain ⟨r, hr, hrad⟩ := exists_radius_mollify_sub_cont hφcont hφc (ε := δ / 2) (by positivity)
  filter_upwards [hb.eventually (Iic_mem_nhds (show (0 : ℝ) < r from hr))] with i hi
  set ρ := (b i).normed volume with hρ
  have hρs : ContDiff ℝ ∞ ρ := (b i).contDiff_normed
  have hρc : HasCompactSupport ρ := (b i).hasCompactSupport_normed
  have hf1 : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hφ1 : LocallyIntegrable φ volume := hφcont.locallyIntegrable
  have hmeas : ∀ h : Plane → ℂ, LocallyIntegrable h volume →
      AEStronglyMeasurable (mollify ρ h) volume := fun h hh =>
    (mollify_contDiff hρs hρc hh).continuous.aestronglyMeasurable
  have hdec : mollify ρ f - f =
      (mollify ρ (f - φ) + (mollify ρ φ - φ)) - (f - φ) := by
    rw [mollify_sub hρs.continuous hρc hf1 hφ1]
    funext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hY := eLpNorm_two_mollify_le hρs hρc (fun x => (b i).nonneg_normed x)
    (b i).integral_normed (hf.sub hφmem)
  have hfφ' : eLpNorm (f - φ) 2 volume ≤ ENNReal.ofReal (δ / 4) := hfφ
  have hmφ := hrad (b i) hi
  calc eLpNorm (mollify ρ f - f) 2 volume
      = eLpNorm ((mollify ρ (f - φ) + (mollify ρ φ - φ)) - (f - φ)) 2 volume := by rw [hdec]
    _ ≤ eLpNorm (mollify ρ (f - φ) + (mollify ρ φ - φ)) 2 volume + eLpNorm (f - φ) 2 volume :=
        eLpNorm_sub_le (by norm_num)
    _ ≤ (eLpNorm (mollify ρ (f - φ)) 2 volume + eLpNorm (mollify ρ φ - φ) 2 volume)
          + eLpNorm (f - φ) 2 volume := by
        gcongr; exact eLpNorm_add_le (by norm_num)
    _ ≤ (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 2)) + ENNReal.ofReal (δ / 4) := by
        gcongr
        exact hY.trans hfφ'
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add hδ4.le (by positivity), ← ENNReal.ofReal_add (by positivity) hδ4.le]
        congr 1; ring
    _ ≤ ε := hδε

/-- Dominated convergence in `L²`: if `‖F n‖ ≤ H` a.e. with `H ∈ L²` and `F n → 0` a.e.
then `‖F n‖₂ → 0`. -/
theorem tendsto_eLpNorm_two_of_dominated {F : ℕ → Plane → ℂ} {H : Plane → ℝ}
    (hH : MemLp H 2 volume) (hF : ∀ n, AEStronglyMeasurable (F n) volume)
    (hb : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ H x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) 2 volume) atTop (𝓝 0) := by
  have hfin : ∫⁻ x, ‖H x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    have h1 := hH.eLpNorm_lt_top
    rw [eLpNorm_two_eq H volume hH.aestronglyMeasurable] at h1
    have h2 := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1.ne
    rw [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
    exact h2.ne
  have h0 : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := (volume : Measure Plane))
      (F := fun n x => ‖F n x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun x => ‖H x‖ₑ ^ (2 : ℝ))
      (fun n => ((hF n).eNorm).pow_const _) (fun n => ?_) hfin ?_
    · simpa using this
    · filter_upwards [hb n] with x hx
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      exact eNorm_le_iff_norm_le.2 (by simpa using hx.trans (le_abs_self _))
    · filter_upwards [hlim] with x hx
      have h3 : Tendsto (fun n => ‖F n x‖ₑ) atTop (𝓝 0) := by
        have := (continuous_eNorm.tendsto (0 : ℂ)).comp hx
        rw [eNorm_zero] at this
        exact this
      have h4 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0 |>.comp h3
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
      exact h4
  have h5 : (fun n => eLpNorm (F n) 2 volume) =
      fun n => (∫⁻ x, ‖F n x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
    funext fun n => eLpNorm_two_eq _ _ (hF n)
  rw [h5]
  have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp h0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  exact this

end Magnetic
