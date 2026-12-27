module

public import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Mollification in `L^p`

On a finite dimensional real normed space `E` with Haar measure, `mollifier n` is a normalised
smooth bump function of radius `1 / (n + 2)` and `moll n f = mollifier n ⋆ f`. Main results:

* `contDiff_moll`: `moll n f` is smooth for `f ∈ L¹_loc`;
* `eLpNorm_moll_le`: `‖moll n f‖_p ≤ ‖f‖_p`, `1 ≤ p < ∞`;
* `tendsto_eLpNorm_moll_sub`: `moll n f → f` in `L^p`, `1 ≤ p < ∞`;
* `ae_tendsto_moll`: `moll n f → f` a.e.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Convolution

public section

namespace Magnetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bump function with radii `1/(2(n+2)) < 1/(n+2)`. -/
@[expose] noncomputable def mollifierBump (E : Type*) [NormedAddCommGroup E] (n : ℕ) :
    ContDiffBump (0 : E) :=
  ⟨1 / (2 * ((n : ℝ) + 2)), 1 / ((n : ℝ) + 2), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

omit [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure] in
lemma tendsto_rOut_mollifierBump :
    Tendsto (fun n => (mollifierBump E n).rOut) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 : (fun n : ℕ => (mollifierBump E n).rOut) = fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
    funext n; simp only [mollifierBump]; push_cast; ring_nf
  rw [h2]
  exact h.comp (tendsto_add_atTop_nat 1)

/-- The normalised mollifier. -/
@[expose] noncomputable def mollifier (n : ℕ) : E → ℝ := (mollifierBump E n).normed volume

/-- Mollification `moll n f = mollifier n ⋆ f`. -/
@[expose] noncomputable def moll (n : ℕ) (f : E → F) : E → F :=
  (mollifier n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
lemma contDiff_mollifier (n : ℕ) : ContDiff ℝ ∞ (mollifier n : E → ℝ) :=
  (mollifierBump E n).contDiff_normed

lemma hasCompactSupport_mollifier (n : ℕ) : HasCompactSupport (mollifier n : E → ℝ) :=
  (mollifierBump E n).hasCompactSupport_normed

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
lemma mollifier_nonneg (n : ℕ) (x : E) : 0 ≤ mollifier n x := (mollifierBump E n).nonneg_normed x

lemma integral_mollifier (n : ℕ) : ∫ x : E, mollifier n x = 1 :=
  (mollifierBump E n).integral_normed

lemma support_mollifier (n : ℕ) :
    Function.support (mollifier n : E → ℝ) = ball 0 (mollifierBump E n).rOut :=
  (mollifierBump E n).support_normed_eq

lemma moll_apply (n : ℕ) (f : E → F) (x : E) :
    moll n f x = ∫ y, (mollifier n (x - y) : ℝ) • f y :=
  convolution_lsmul_swap (μ := (volume : Measure E)) (x := x)

/-- Mollifications of locally integrable functions are smooth. -/
theorem contDiff_moll (n : ℕ) {f : E → F} (hf : LocallyIntegrable f) : ContDiff ℝ ∞ (moll n f) :=
  (hasCompactSupport_mollifier n).contDiff_convolution_left _ (contDiff_mollifier n) hf

lemma moll_sub (n : ℕ) {f g : E → F} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) :
    moll n (f - g) = moll n f - moll n g := by
  funext x
  have hψ : Continuous fun y : E => (mollifier n (x - y) : ℝ) :=
    (contDiff_mollifier n).continuous.comp (continuous_const.sub continuous_id)
  have hψc : HasCompactSupport fun y : E => (mollifier n (x - y) : ℝ) :=
    (hasCompactSupport_mollifier n).comp_homeomorph (Homeomorph.subLeft x)
  simp only [moll_apply, Pi.sub_apply, smul_sub]
  exact integral_sub (hf.integrable_smul_left_of_hasCompactSupport hψ hψc)
    (hg.integrable_smul_left_of_hasCompactSupport hψ hψc)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure] [NormedSpace ℝ F] in
private lemma lintegral_rpow_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (f : E → F)
    (ν : Measure E) [IsProbabilityMeasure ν] (hf : AEStronglyMeasurable f ν) :
    (∫⁻ x, ‖f x‖ₑ ∂ν) ^ p.toReal ≤ ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp'
  have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := f) hp
  rw [eLpNorm_one_eq_lintegral_eNorm hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) hp' hf] at h
  have h2 := ENNReal.rpow_le_rpow h hp0.le
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at h2

private lemma eNorm_moll_rpow_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (n : ℕ) {f : E → F}
    (hf : StronglyMeasurable f) (x : E) :
    ‖moll n f x‖ₑ ^ p.toReal ≤
      ∫⁻ y, ENNReal.ofReal (mollifier n (x - y)) * ‖f y‖ₑ ^ p.toReal := by
  have hρ : Continuous (mollifier n : E → ℝ) := (contDiff_mollifier n).continuous
  set w : E → ℝ≥0∞ := fun y => ENNReal.ofReal (mollifier n (x - y)) with hw
  have hwm : Measurable w :=
    (hρ.comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  have hw1 : ∫⁻ y, w y = 1 := by
    simp only [hw]
    rw [lintegral_sub_left_eq_self (μ := volume) (fun y : E => ENNReal.ofReal (mollifier n y)) x,
      ← ofReal_integral_eq_lintegral_ofReal
        (hρ.integrable_of_hasCompactSupport (hasCompactSupport_mollifier n))
        (Eventually.of_forall (mollifier_nonneg n)), integral_mollifier]
    simp
  have : IsProbabilityMeasure (volume.withDensity w) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hw1]⟩
  have h2 : ‖moll n f x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∂(volume.withDensity w) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hwm hf.eNorm, moll_apply]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
    simp only [eNorm_smul, Pi.mul_apply, hw]
    rw [Real.eNorm_of_nonneg (mollifier_nonneg n _)]
  calc ‖moll n f x‖ₑ ^ p.toReal ≤ (∫⁻ y, ‖f y‖ₑ ∂(volume.withDensity w)) ^ p.toReal :=
        ENNReal.rpow_le_rpow h2 ENNReal.toReal_nonneg
    _ ≤ ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂(volume.withDensity w) :=
        lintegral_rpow_le hp hp' f _ hf.aestronglyMeasurable
    _ = _ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hwm (hf.eNorm.pow_const _)]
        rfl

/-- **Young's inequality** for mollifiers: `‖moll n f‖_p ≤ ‖f‖_p`, `1 ≤ p < ∞`. -/
theorem eLpNorm_moll_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (n : ℕ) {f : E → F}
    (hf : MemLp f p volume) : eLpNorm (moll n f) p volume ≤ eLpNorm f p volume := by
  have hρ : Continuous (mollifier n : E → ℝ) := (contDiff_mollifier n).continuous
  have hmc : Continuous (moll n f) := (contDiff_moll n (hf.locallyIntegrable hp)).continuous
  set f' := hf.aestronglyMeasurable.mk f with hf'
  have hfm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hmol : moll n f = moll n f' := by
    funext x
    rw [moll_apply, moll_apply]
    exact integral_congr_ae (hae.mono fun y hy => by simp [hy])
  have hp0 : p ≠ 0 := by positivity
  rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hmc.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hfm.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [hmol]
  calc ∫⁻ x, ‖moll n f' x‖ₑ ^ p.toReal
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (mollifier n (x - y)) * ‖f' y‖ₑ ^ p.toReal :=
        lintegral_mono fun x => eNorm_moll_rpow_le hp hp' n hfm x
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (mollifier n (x - y)) * ‖f' y‖ₑ ^ p.toReal := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        have h1 : Measurable fun q : E × E => ENNReal.ofReal (mollifier n (q.1 - q.2)) :=
          (hρ.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
        exact h1.mul ((hfm.eNorm.pow_const _).comp measurable_snd)
    _ = ∫⁻ y, ‖f' y‖ₑ ^ p.toReal := by
        refine lintegral_congr fun y => ?_
        have h1 : Measurable fun x : E => ENNReal.ofReal (mollifier n (x - y)) :=
          (hρ.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
        rw [lintegral_mul_const _ h1,
          lintegral_sub_right_eq_self (μ := volume) (fun x : E => ENNReal.ofReal (mollifier n x)) y,
          ← ofReal_integral_eq_lintegral_ofReal
            (hρ.integrable_of_hasCompactSupport (hasCompactSupport_mollifier n))
            (Eventually.of_forall (mollifier_nonneg n)), integral_mollifier]
        simp

lemma memLp_moll {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (n : ℕ) {f : E → F}
    (hf : MemLp f p volume) : MemLp (moll n f) p volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by positivity)).2
    ((eLpNorm_moll_le hp hp' n hf).trans_lt hf.eLpNorm_lt_top)

/-- Mollification converges in `L^p` for continuous compactly supported functions. -/
private lemma tendsto_moll_of_continuous [CompleteSpace F] {p : ℝ≥0∞} (hp' : p ≠ ⊤)
    {φ : E → F} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => eLpNorm (moll n φ - φ) p volume) atTop (𝓝 0) := by
  set K : Set E := cthickening 1 (tsupport φ) with hK
  have hKc : IsCompact K := hc.cthickening
  set M : ℝ≥0∞ := volume K ^ (1 / p.toReal) with hM
  have hMfin : M ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hKc.measure_lt_top.ne).ne
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal η * M) (𝓝 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const (b := M)
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)) (Or.inr hMfin)
    simpa using h1
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨η, hη, hη0⟩ : ∃ η : ℝ, ENNReal.ofReal η * M ≤ ε ∧ 0 < η :=
    (((ENNReal.tendsto_nhds_zero.1 hlim ε hε).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨r, hr0, hr⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hφ) η hη0
  filter_upwards [(tendsto_rOut_mollifierBump (E := E)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < min r 1 from lt_min hr0 one_pos))] with n hn
  have hn1 : (mollifierBump E n).rOut < r := hn.trans_le (min_le_left _ _)
  have hn2 : (mollifierBump E n).rOut < 1 := hn.trans_le (min_le_right _ _)
  have hdist : ∀ x, dist (moll n φ x) (φ x) ≤ η := fun x =>
    (mollifierBump E n).dist_normed_convolution_le hφ.aestronglyMeasurable fun y hy =>
      (hr ((mem_ball.1 hy).trans hn1)).le
  have hs1 : (moll n φ).support ⊆ K := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y, (mollifier n (x - y) : ℝ) • φ y ≠ 0 := by
      by_contra! hcon
      exact hx (by simp only [moll_apply, hcon, integral_zero])
    have hy1 : x - y ∈ ball (0 : E) (mollifierBump E n).rOut := by
      rw [← support_mollifier]
      exact fun h => hy (by simp [h])
    have hy2 : y ∈ tsupport φ := subset_tsupport _ (fun h => hy (by simp [h]))
    refine mem_cthickening_of_dist_le x y 1 _ hy2 ?_
    rw [dist_eq_norm]
    exact ((mem_ball_zero_iff.1 hy1).trans hn2).le
  have hs2 : φ.support ⊆ K := (subset_tsupport φ).trans (self_subset_cthickening _)
  have hmeas : AEStronglyMeasurable (moll n φ - φ) volume :=
    ((contDiff_moll n hφ.locallyIntegrable).continuous.sub hφ).aestronglyMeasurable
  exact (eLpNorm_sub_le_of_dist_bdd (volume : Measure E) hp'
    hKc.measurableSet.nullMeasurableSet hη0.le hmeas hdist hs1 hs2).trans hη

/-- **Mollifiers converge in `L^p`**, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_moll_sub [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {f : E → F} (hf : MemLp f p volume) :
    Tendsto (fun n => eLpNorm (moll n f - f) p volume) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  obtain ⟨φ, hφc, hfφ, hφ, hφm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp' hε3
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (tendsto_moll_of_continuous hp' hφ hφc) (ε / 3)
    (pos_iff_ne_zero.2 hε3)] with n hn
  have hdec : moll n f - f = (moll n (f - φ) + (moll n φ - φ)) - (f - φ) := by
    rw [moll_sub n (hf.locallyIntegrable hp) hφ.locallyIntegrable]
    abel
  have hY := (eLpNorm_moll_le hp hp' n (hf.sub hφm)).trans hfφ
  calc eLpNorm (moll n f - f) p volume
      = eLpNorm ((moll n (f - φ) + (moll n φ - φ)) - (f - φ)) p volume := by rw [hdec]
    _ ≤ eLpNorm (moll n (f - φ) + (moll n φ - φ)) p volume + eLpNorm (f - φ) p volume :=
        eLpNorm_sub_le hp
    _ ≤ (eLpNorm (moll n (f - φ)) p volume + eLpNorm (moll n φ - φ) p volume)
          + eLpNorm (f - φ) p volume := by
        gcongr; exact eLpNorm_add_le hp
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := by gcongr
    _ = ε := ENNReal.add_thirds ε

/-- Mollifiers converge almost everywhere. -/
theorem ae_tendsto_moll [CompleteSpace F] {f : E → F} (hf : LocallyIntegrable f) :
    ∀ᵐ x, Tendsto (fun n => moll n f x) atTop (𝓝 (f x)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    tendsto_rOut_mollifierBump (Eventually.of_forall fun n => ?_) hf
  simp only [mollifierBump]
  have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  apply le_of_eq
  field_simp

/-- On points whose `δ`-ball lies in `S`, mollifying `S.indicator f` and mollifying `f` agree. -/
lemma moll_indicator_eq {n : ℕ} {S : Set E} {x : E}
    (hx : ball x (mollifierBump E n).rOut ⊆ S) (f : E → F) :
    moll n (S.indicator f) x = ∫ y, (mollifier n (x - y) : ℝ) • f y := by
  rw [moll_apply]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : mollifier n (x - y) = 0
  · simp [hy]
  · have h1 : x - y ∈ ball (0 : E) (mollifierBump E n).rOut := by
      rw [← support_mollifier]; exact hy
    have h2 : y ∈ S := hx (by simpa [dist_eq_norm, norm_sub_rev] using h1)
    simp [indicator_of_mem h2]

end Magnetic
