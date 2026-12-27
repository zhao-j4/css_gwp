module

public import css_gwp.Tension.TimeRegularity.Basic
public import css_gwp.Gauge.GaugeTransform.Regular
public import css_gwp.Magnetic.Parabolic.Norms
public import css_gwp.Tension.Defs
import css_gwp.Difference.Distance

/-!
# Auxiliary facts for the strong convergence of Section 11

Measurability in the heat-time of the norms of the jets of a smooth solution, the continuity of
frequency envelopes, and the splitting of an `L²_{ds/s}` norm into low and high heat-times.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {lam T S : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ} {X X' : ℝ → ℝ → FEConfig}

private lemma strong_maps {t : ℝ} (ht : t ∈ Icc 0 T) :
    MapsTo (fun z : HPlane => ((z.1, (t, z.2)) : DSpace)) (slab S) (dboxClosed T S) :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1, ht, mem_univ _⟩

/-- The norm of the difference of the jets of length `n` is measurable in the heat-time. -/
theorem IsSmoothDP.strong_aemeasurable_diff (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S A' φ' X') (hT : 0 < T) (hS : 0 < S) {t : ℝ} (ht : t ∈ Icc 0 T)
    (α : ℝ) (n : ℕ) :
    AEMeasurable (pathNormDiff (A.slice t) (A'.slice t) α n 2 (dslice φ t) (dslice φ' t))
      (volume.restrict (Ioo 0 S)) := by
  unfold pathNormDiff planeNormDiff
  refine (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ (α + n / 2))).aemeasurable.mul
    (Finset.aemeasurable_fun_sum _ fun J _ => ?_)
  set F : HPlane → ℂ := fun z => boxDs T S A (List.ofFn J) φ (z.1, (t, z.2)) -
    boxDs T S A' (List.ofFn J) φ' (z.1, (t, z.2)) with hF
  have hFc : ContinuousOn F (slab S) :=
    ((contDiffOn_boxDs hT hS h.smooth_A h.smooth_φ _).continuousOn.comp (by fun_prop)
      (strong_maps ht)).sub
    ((contDiffOn_boxDs hT hS h'.smooth_A h'.smooth_φ _).continuousOn.comp (by fun_prop)
      (strong_maps ht))
  refine (aemeasurable_sliceNorm hFc 2).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)
  have hs' := Ioo_subset_Icc_self hs
  refine congrArg (fun g => eLpNorm g 2 volume) (funext fun x => ?_)
  have h1 := congrFun (iterCovD_slice_eq_of_mem_Icc hT hS h.smooth_A h.smooth_φ hs' ht
    (List.ofFn J)) x
  have h2 := congrFun (iterCovD_slice_eq_of_mem_Icc hT hS h'.smooth_A h'.smooth_φ hs' ht
    (List.ofFn J)) x
  exact (congrArg₂ (· - ·) h1 h2).symm

/-- The triangle inequality for the weighted norms of the jets. -/
theorem strong_pathNormDiff_le (a a' : ℝ → Plane → Plane →L[ℝ] ℝ) (α : ℝ) (n : ℕ)
    (u u' : ℝ → Plane → ℂ) (s : ℝ) :
    pathNormDiff a a' α n 2 u u' s ≤ pathNorm a α n 2 u s + pathNorm a' α n 2 u' s := by
  unfold pathNormDiff pathNorm planeNormDiff planeNorm
  rw [← mul_add, ← Finset.sum_add_distrib]
  gcongr with J
  exact eLpNorm_sub_le one_le_two

/-- The weight `-1/2` is `s^{-1/2}` times the weight `0`, hence harmless for `s ≥ r`. -/
theorem strong_pathNormDiff_high_le (a a' : ℝ → Plane → Plane →L[ℝ] ℝ) (n : ℕ)
    (u u' : ℝ → Plane → ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    pathNormDiff a a' (-(1 / 2)) n 2 u u' s ≤
      ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * pathNormDiff a a' 0 n 2 u u' s := by
  have hs : 0 < s := hr.trans_le hrs
  have h1 : s ^ (-(1 / 2) + (n : ℝ) / 2) ≤ r ^ (-(1 / 2) : ℝ) * s ^ (0 + (n : ℝ) / 2) := by
    rw [Real.rpow_add hs, zero_add]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr hrs (by norm_num))
      (Real.rpow_nonneg hs.le _)
  unfold pathNormDiff
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h1) le_rfl

/-- A frequency envelope is continuous. -/
theorem IsEnvelope.strong_continuousOn {c f : ℝ → ℝ≥0∞} (h : IsEnvelope S c f) :
    ContinuousOn c (Ioc 0 S) := by
  intro s hs
  set K : ℝ → ℝ≥0∞ := fun s' =>
    ENNReal.ofReal (max ((s' / s) ^ (1 / 1000 : ℝ)) ((s / s') ^ (1 / 1000 : ℝ))) with hK
  have hKt : Tendsto K (𝓝[Ioc 0 S] s) (𝓝 1) := by
    have hc : ContinuousAt (fun s' : ℝ =>
        max ((s' / s) ^ (1 / 1000 : ℝ)) ((s / s') ^ (1 / 1000 : ℝ))) s :=
      ((continuousAt_id.div_const s).rpow_const (Or.inr (by norm_num))).max
        ((continuousAt_const.div continuousAt_id hs.1.ne').rpow_const (Or.inr (by norm_num)))
    have h1 := (ENNReal.tendsto_ofReal hc.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioc 0 S))
    simpa [hK, div_self hs.1.ne'] using h1
  have hcs := h.finite s hs
  have hup : Tendsto (fun s' => K s' * c s) (𝓝[Ioc 0 S] s) (𝓝 (c s)) := by
    simpa using ENNReal.Tendsto.mul_const hKt (Or.inr hcs)
  have hlo : Tendsto (fun s' => c s / K s') (𝓝[Ioc 0 S] s) (𝓝 (c s)) := by
    simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul (a := c s)
      (tendsto_inv_iff.2 hKt) (Or.inr hcs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s' hs'
    exact ENNReal.div_le_of_le_mul' (h.slow s hs s' hs')
  · filter_upwards [self_mem_nhdsWithin] with s' hs'
    have h2 := h.slow s' hs' s hs
    rw [max_comm] at h2
    exact h2

/-- The `L²_{ds/s}` norm as a Lebesgue integral. -/
theorem strong_scaleNorm_two {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Ioo 0 S))) :
    scaleNorm (Ioo 0 S) 2 g =
      (∫⁻ s in Ioo 0 S, (g s * ENNReal.ofReal s⁻¹ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hg' : AEStronglyMeasurable g (heatMeasure (Ioo 0 S)) :=
    (hg.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
  rw [scaleNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg',
    heatMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self, Pi.mul_apply]
  congr 1
  refine lintegral_congr fun s => ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num [mul_comm]

/-- Splitting of an `L²_{ds/s}` norm: a bound by two envelopes for low heat-times and by another
function for high heat-times. -/
theorem strong_split {r : ℝ} (hr : r ∈ Ioo 0 S) {g c c' low : ℝ → ℝ≥0∞} {B K : ℝ≥0∞}
    (hB : B ≠ ⊤) (hK : K ≠ ⊤) (hg : AEMeasurable g (volume.restrict (Ioo 0 S)))
    (hc : AEMeasurable c (volume.restrict (Ioo 0 S)))
    (hc' : AEMeasurable c' (volume.restrict (Ioo 0 S)))
    (hlow : AEMeasurable low (volume.restrict (Ioo 0 S)))
    (h1 : ∀ s ∈ Ioo 0 r, g s ≤ B * c s + B * c' s) (h2 : ∀ s ∈ Ico r S, g s ≤ K * low s) :
    scaleNorm (Ioo 0 S) 2 g ≤
      B * (∫⁻ s in Ioo 0 r, c s ^ 2 * ENNReal.ofReal s⁻¹) ^ (1 / 2 : ℝ) +
        B * (∫⁻ s in Ioo 0 r, c' s ^ 2 * ENNReal.ofReal s⁻¹) ^ (1 / 2 : ℝ) +
        K * scaleNorm (Ioo 0 S) 2 low := by
  set w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal s⁻¹ ^ (1 / 2 : ℝ) with hw
  have hwm : AEMeasurable w (volume.restrict (Ioo 0 S)) :=
    (by fun_prop : Measurable w).aemeasurable
  set N : (ℝ → ℝ≥0∞) → ℝ≥0∞ := fun f =>
    (∫⁻ s in Ioo 0 S, f s ^ (2 : ℝ)) ^ (1 / 2 : ℝ) with hN
  have hadd : ∀ f f' : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioo 0 S)) →
      AEMeasurable f' (volume.restrict (Ioo 0 S)) → N (f + f') ≤ N f + N f' :=
    fun f f' hf hf' => ENNReal.lintegral_Lp_add_le hf hf' one_le_two
  have hmul : ∀ (a : ℝ≥0∞) (f : ℝ → ℝ≥0∞), a ≠ ⊤ → N (fun s => a * f s) = a * N f := by
    intro a f ha
    simp only [hN, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two (α := ℝ))]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two ha),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have hcut : ∀ f : ℝ → ℝ≥0∞, N ((Iio r).indicator fun s => f s * w s) =
      (∫⁻ s in Ioo 0 r, f s ^ 2 * ENNReal.ofReal s⁻¹) ^ (1 / 2 : ℝ) := by
    intro f
    have hind : (fun s => (Iio r).indicator (fun s => f s * w s) s ^ (2 : ℝ)) =
        (Iio r).indicator fun s => f s ^ 2 * ENNReal.ofReal s⁻¹ := by
      funext s
      by_cases hs : s ∈ Iio r
      · simp only [indicator_of_mem hs, hw]
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ENNReal.rpow_two]
        norm_num
      · simp [indicator_of_notMem hs]
    have hset : Iio r ∩ Ioo 0 S = Ioo 0 r := by
      ext s
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hr.2⟩⟩
    simp only [hN, hind]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hset]
  set F := (Iio r).indicator fun s => c s * w s with hF
  set F' := (Iio r).indicator fun s => c' s * w s with hF'
  have hFm : AEMeasurable F (volume.restrict (Ioo 0 S)) :=
    (hc.mul hwm).indicator measurableSet_Iio
  have hF'm : AEMeasurable F' (volume.restrict (Ioo 0 S)) :=
    (hc'.mul hwm).indicator measurableSet_Iio
  set L : ℝ → ℝ≥0∞ := fun s => low s * w s with hL
  have hLm : AEMeasurable L (volume.restrict (Ioo 0 S)) := hlow.mul hwm
  have hBF : AEMeasurable (fun s => B * F s) (volume.restrict (Ioo 0 S)) := hFm.const_mul B
  have hBF' : AEMeasurable (fun s => B * F' s) (volume.restrict (Ioo 0 S)) := hF'm.const_mul B
  have hKL : AEMeasurable (fun s => K * L s) (volume.restrict (Ioo 0 S)) := hLm.const_mul K
  have hmono : N (fun s => g s * w s) ≤
      N (((fun s => B * F s) + fun s => B * F' s) + fun s => K * L s) := by
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    refine ENNReal.rpow_le_rpow ?_ zero_le_two
    simp only [Pi.add_apply, hF, hF', hL]
    by_cases h : s < r
    · rw [indicator_of_mem (mem_Iio.2 h), indicator_of_mem (mem_Iio.2 h)]
      refine le_add_right ?_
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_le_mul' (h1 s ⟨hs.1, h⟩) le_rfl
    · refine le_add_left ?_
      rw [← mul_assoc]
      exact mul_le_mul' (h2 s ⟨not_lt.1 h, hs.2⟩) le_rfl
  rw [strong_scaleNorm_two hg, strong_scaleNorm_two hlow]
  refine hmono.trans ((hadd _ _ (hBF.add hBF') hKL).trans ?_)
  refine (add_le_add (hadd _ _ hBF hBF') le_rfl).trans_eq ?_
  rw [hmul B F hB, hmul B F' hB, hmul K L hK, hF, hF', hcut, hcut]

/-- A nonnegative family which is, up to any `ε`, bounded by a family tending to zero, tends to
zero. -/
theorem strong_tendsto_zero {ι : Type*} {l : Filter ι} {F : ι → ℝ≥0∞}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ → ∃ g : ι → ℝ≥0∞, Tendsto g l (𝓝 0) ∧ ∀ i, F i ≤ ε + g i) :
    Tendsto F l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set ε' := min ε 1 with hε'
  have h0 : 0 < ε' := lt_min hε one_pos
  have ht : ε' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h2 : 0 < ε' / 2 := ENNReal.half_pos h0.ne'
  obtain ⟨g, hg, hF⟩ := h (ε' / 2) h2 (ne_top_of_le_ne_top ht ENNReal.half_le_self)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hg _ h2] with i hi
  calc F i ≤ ε' / 2 + g i := hF i
    _ ≤ ε' / 2 + ε' / 2 := add_le_add le_rfl hi
    _ = ε' := ENNReal.add_halves _
    _ ≤ ε := min_le_left _ _

end Magnetic
