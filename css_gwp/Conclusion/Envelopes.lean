module

public import css_gwp.Conclusion.Defs
import css_gwp.Conclusion.Envelopes.Data
import css_gwp.Conclusion.Basic
import css_gwp.Caloric.GeneralMetric
import css_gwp.Caloric.Uniqueness
import css_gwp.Caloric.FrequencyEnvelope

/-!
# Section 11: the frequency envelopes of a convergent sequence

`ct_envelopes`: for a sequence of smooth solutions of (dP-CSS) in caloric-temporal gauge whose
data converge in `𝔈`, the data have frequency envelopes which are uniformly bounded and whose
tails at small heat-times are uniformly small, (11.1).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

private lemma env_sq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) one_le_two
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
  simp only [ENNReal.rpow_two] at h
  rwa [mul_add] at h

/-- The integral of a square against `ds/s` is bounded by the square of the `L²_{ds/s}` norm. -/
private lemma env_lintegral_le (S : ℝ) (f : ℝ → ℝ≥0∞)
    (hf : scaleNorm (Ioo 0 S) 2 f ≠ ⊤) :
    AEMeasurable f (volume.restrict (Ioo 0 S)) ∧
      ∫⁻ s in Ioo 0 S, f s ^ 2 * ENNReal.ofReal s⁻¹ ≤ scaleNorm (Ioo 0 S) 2 f ^ 2 := by
  have hm : AEStronglyMeasurable f (heatMeasure (Ioo 0 S)) := by
    by_contra hn
    exact hf (eLpNorm_of_not_aestronglyMeasurable hn)
  have hac : volume.restrict (Ioo (0 : ℝ) S) ≪ heatMeasure (Ioo 0 S) := by
    refine withDensity_absolutelyContinuous'
      (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹).aemeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      (ENNReal.ofReal_pos.2 (inv_pos.2 hs.1)).ne'
  refine ⟨hm.aemeasurable.mono_ac hac, le_of_eq ?_⟩
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := heatMeasure (Ioo 0 S)) (f := f)
    (p := 2) two_ne_zero hm
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two, eNorm_eq_self] at h1
  rw [scaleNorm, h1, heatMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact lintegral_congr fun s => mul_comm _ _

/-- The tail at small heat-times of a finite integral tends to zero. -/
private lemma env_tail {S : ℝ} (hS : 0 < S) (f : ℝ → ℝ≥0∞) (hf : ∫⁻ s in Ioo 0 S, f s ≠ ⊤) :
    Tendsto (fun r => ∫⁻ s in Ioo 0 r, f s) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => (volume.restrict (Ioo 0 S)) (Ioo 0 r)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [ENNReal.ofReal_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun r => ?_
    refine (Measure.restrict_apply_le _ _).trans ?_
    rw [Real.volume_Ioo, sub_zero]
  have h3 := tendsto_setLIntegral_zero (μ := volume.restrict (Ioo 0 S)) (f := f) hf h1
  refine h3.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with r hr
  rw [Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo_right hr.2.le)]

/-- (11.1): envelopes with uniformly small tails. -/
theorem ct_envelopes {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {X : ℕ → ℝ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : IsSmoothCTSeq lam T S Γ A φ X X₀) :
    ∃ (K : ℝ≥0) (c : ℕ → ℝ → ℝ≥0∞),
      (∀ n, IsPathEnvelope K lam S (X n 0 0) ((A n).slice 0) (dslice (φ n) 0) (c n)) ∧
      (∃ C : ℝ≥0, ∀ n, ∀ s ∈ Ioc 0 S, c n s ≤ C) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ r ∈ Ioo 0 S, ∀ n,
        ∫⁻ s in Ioo 0 r, c n s ^ 2 * ENNReal.ofReal s⁻¹ ≤ ε := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  choose B ψ hext heq using fun n => weakStep_slice hlam hT hS (h.sol n) h0
  obtain ⟨K, hK⟩ := isFreqEnvelope_freqEnv
  set c : ℕ → ℝ → ℝ≥0∞ := fun n => freqEnv lam S (X n 0 0) (B n) (ψ n) with hc
  have henv : ∀ n, IsFreqEnvelope K lam S (X n 0 0) (B n) (ψ n) (c n) :=
    fun n => hK lam S _ _ _ hlam (hext n)
  obtain ⟨Ka, E, ha, hE⟩ := weakStep_bounded lam h.conv
  have hbound : ∀ n, ∀ s ∈ Ioc 0 S, c n s ^ 2 ≤ 2 * K * E := fun n s hs =>
    ((henv n).le_fullEnergy hs).trans (mul_le_mul' le_rfl (hE n))
  have hfin : ∀ n, ∫⁻ s in Ioo 0 S, c n s ^ 2 * ENNReal.ofReal s⁻¹ ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
      ((henv n).energy.trans (mul_le_mul' le_rfl (hE n)))
  refine ⟨K, c, fun n => (heq n).toIsSliceGauge.isPathEnvelope (henv n), ?_, ?_⟩
  · refine ⟨((2 * K * E : ℝ≥0) : ℝ≥0∞).toNNReal + 1, fun n s hs => ?_⟩
    rw [ENNReal.toNNReal_coe]
    have h1 := hbound n s hs
    rcases le_total (c n s) 1 with hc1 | hc1
    · exact hc1.trans (by exact_mod_cast le_add_self)
    · refine (le_self_pow₀ hc1 two_ne_zero).trans (h1.trans ?_)
      exact_mod_cast le_self_add
  intro ε hε
  -- the envelopes are a Cauchy sequence in `L²_{ds/s}`
  obtain ⟨C, hC⟩ := CaloricExt.env_lipschitz (S := S) hlam Ka
  set F : ℕ → CaloricExt lam S := fun n =>
    ⟨X n 0 0, Gauge.zero, X n 0 0, B n, ψ n, hext n,
      FEConfig.Equiv.isGaugeTransform ⟨fun _ => Filter.EventuallyEq.rfl,
        Filter.EventuallyEq.rfl⟩⟩ with hF
  have hFa : ∀ n k, eLpNorm ((F n).X.a k) 4 volume ≤ Ka := fun n k =>
    (Finset.single_le_sum (f := fun k => eLpNorm ((X n 0 0).a k) 4 volume) (fun _ _ => zero_le)
      (Finset.mem_univ k)).trans (ha n)
  set d : ℕ → ℕ → ℝ → ℝ≥0∞ := fun n m s => (c n s - c m s) + (c m s - c n s) with hd
  have hlip : ∀ n m, scaleNorm (Ioo 0 S) 2 (d n m) ≤ C * distE (X n 0 0) (X m 0 0) :=
    fun n m => hC (F n) (F m) (hFa n) (hFa m)
  have hcau : Tendsto (fun p : ℕ × ℕ => (C : ℝ≥0∞) * distE (X p.1 0 0) (X p.2 0 0)) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (weakStep_cauchy h.conv) (a := (C : ℝ≥0∞))
      (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at this
  set η : ℝ≥0∞ := min (ε / 4) 1 with hη
  have hη0 : 0 < η := lt_min (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have h4η : 4 * η ≤ ε :=
    (mul_le_mul' le_rfl (min_le_left _ _)).trans_eq
      (ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top)
  obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1 (hcau.eventually (ge_mem_nhds hη0))
  set m := max N₁ N₂ with hm
  -- a common radius for the first `m + 1` envelopes
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 S ∧
      ∀ n ∈ Finset.range (m + 1), ∫⁻ s in Ioo 0 r, c n s ^ 2 * ENNReal.ofReal s⁻¹ ≤ η := by
    refine Filter.Eventually.and (Ioo_mem_nhdsGT hS) ?_
    rw [eventually_all_finset]
    exact fun n _ => (env_tail hS _ (hfin n)).eventually (ge_mem_nhds hη0)
  obtain ⟨r, hr, htail⟩ := hsmall.exists
  refine ⟨r, hr, fun n => ?_⟩
  rcases le_or_gt n m with hn | hn
  · refine (htail n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).trans (le_trans ?_ h4η)
    exact le_mul_of_one_le_left' (by norm_num)
  have hnm : (C : ℝ≥0∞) * distE (X n 0 0) (X m 0 0) ≤ η :=
    hN (n, m) ⟨(le_max_left _ _).trans hn.le, le_max_right _ _⟩
  have hdη : scaleNorm (Ioo 0 S) 2 (d n m) ≤ η := (hlip n m).trans hnm
  have hdt : scaleNorm (Ioo 0 S) 2 (d n m) ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hη1) hdη
  obtain ⟨hdm, hdi⟩ := env_lintegral_le S (d n m) hdt
  have hsub : Ioo 0 r ⊆ Ioo 0 S := Ioo_subset_Ioo_right hr.2.le
  have hdr : ∫⁻ s in Ioo 0 r, d n m s ^ 2 * ENNReal.ofReal s⁻¹ ≤ η := by
    refine (lintegral_mono_set hsub).trans (hdi.trans ?_)
    refine (pow_le_pow_left' hdη 2).trans ?_
    rw [sq]
    exact (mul_le_mul' le_rfl hη1).trans_eq (mul_one _)
  have hmeas : AEMeasurable (fun s => 2 * (d n m s ^ 2 * ENNReal.ofReal s⁻¹))
      (volume.restrict (Ioo 0 r)) :=
    (((hdm.mono_set hsub).pow_const 2).mul
      (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹).aemeasurable).const_mul _
  have hpt : ∀ s, c n s ^ 2 * ENNReal.ofReal s⁻¹ ≤
      2 * (c m s ^ 2 * ENNReal.ofReal s⁻¹) + 2 * (d n m s ^ 2 * ENNReal.ofReal s⁻¹) := by
    intro s
    have h1 : c n s ≤ c m s + d n m s :=
      le_add_tsub.trans (add_le_add le_rfl le_self_add)
    refine (mul_le_mul' ((pow_le_pow_left' h1 2).trans (env_sq_add_le _ _)) le_rfl).trans_eq ?_
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right' _ hmeas, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine (add_le_add (mul_le_mul' le_rfl (htail m (Finset.mem_range.2 (Nat.lt_succ_self m))))
    (mul_le_mul' le_rfl hdr)).trans (le_trans (le_of_eq ?_) h4η)
  ring

end Magnetic
