module

public import css_gwp.Strichartz.Defs
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 8: decomposing a mixed norm in time

The function `t ↦ ‖u(t)‖_{L^q}` is measurable for `u ∈ C^∞([0, T]; H^∞)`, and its `L^p` norm on
`(0, T)` is at most `N^{1/p}` times the largest of the norms on `N` equal subintervals.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `t ↦ ‖u(t)‖_{L^q}` is measurable on `(0, T)`. -/
theorem paralin_aemeasurable_eLpNorm_slice {T : ℝ} (hT : 0 ≤ T) {u : HPlane → ℂ}
    (hu : ContinuousOn u (Icc 0 T ×ˢ univ)) {q : ℝ≥0∞} (hq : q ≠ 0) :
    AEMeasurable (fun t => eLpNorm (sl u t) q volume) (volume.restrict (Ioo 0 T)) := by
  set w : ℝ → Plane → ℂ := fun t x => u ((projIcc 0 T hT t : ℝ), x) with hw
  have hwc : Continuous (Function.uncurry w) :=
    hu.comp_continuous (((continuous_subtypeVal.comp continuous_projIcc).comp
      continuous_fst).prodMk continuous_snd) fun z => ⟨(projIcc 0 T hT z.1).2, mem_univ _⟩
  have hx : ∀ t, Continuous (w t) := fun t => hwc.comp (continuous_const.prodMk continuous_id)
  have ht : ∀ x, Continuous fun t => w t x := fun x =>
    hwc.comp (continuous_id.prodMk continuous_const)
  have hm : Measurable fun t => eLpNorm (w t) q volume := by
    by_cases hq' : q = ⊤
    · have e1 : (fun t => eLpNorm (w t) q volume) = fun t => ⨆ x, ‖w t x‖ₑ := by
        funext t
        rw [hq', eLpNorm_exponent_top (hx t).aestronglyMeasurable]
        refine le_antisymm (essSup_le_of_ae_le _ (ae_of_all _ fun x =>
          le_iSup (fun x => ‖w t x‖ₑ) x)) (iSup_le fun x => ?_)
        by_contra hlt
        rw [not_le] at hlt
        have hpos := (isOpen_lt continuous_const (hx t).eNorm).measure_pos volume ⟨x, hlt⟩
        refine hpos.ne' (measure_mono_null (fun y hy => ?_)
          (ae_iff.1 (eNorm_ae_le_eLpNormEssSup (w t) volume)))
        exact not_le.2 hy
      rw [e1]
      exact (lowerSemicontinuous_iSup fun x => (ht x).eNorm.lowerSemicontinuous).measurable
    · have e1 : (fun t => eLpNorm (w t) q volume) =
          fun t => (∫⁻ x, ‖w t x‖ₑ ^ q.toReal) ^ (1 / q.toReal) := funext fun t =>
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq' (hx t).aestronglyMeasurable
      rw [e1]
      exact ((hwc.eNorm.measurable.pow_const _).lintegral_prod_right').pow_const _
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htI
  congr 1
  funext x
  simp only [hw, sl]
  rw [projIcc_of_mem hT (Ioo_subset_Icc_self htI)]

private theorem paralin_Ioc_subset (h : ℝ) (N : ℕ) :
    Ioc 0 ((N : ℝ) * h) ⊆ ⋃ k : Fin N, Ioc ((k : ℝ) * h) (((k : ℝ) + 1) * h) := by
  induction N with
  | zero => simp
  | succ n ih =>
    refine (Ioc_subset_Ioc_union_Ioc (b := (n : ℝ) * h)).trans (union_subset ?_ ?_)
    · exact ih.trans (iUnion_subset fun k => subset_iUnion
        (fun k : Fin (n + 1) => Ioc ((k : ℝ) * h) (((k : ℝ) + 1) * h)) k.castSucc)
    · refine subset_trans ?_ (subset_iUnion
        (fun k : Fin (n + 1) => Ioc ((k : ℝ) * h) (((k : ℝ) + 1) * h)) (Fin.last n))
      simp

/-- If the `L^p` norm of `f` is at most `B` on each of the `N` intervals of length `T / N` which
make up `(0, T)`, then it is at most `N^{1/p} B` on `(0, T)`. -/
theorem paralin_eLpNorm_le_of_partition {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo 0 T))) {p : ℝ≥0∞} (hp : p ≠ 0) {N : ℕ}
    (hN : 0 < N) {B : ℝ≥0∞}
    (h : ∀ k : Fin N, eLpNorm f p
      (volume.restrict (Ioo ((k : ℝ) * (T / N)) (((k : ℝ) + 1) * (T / N)))) ≤ B) :
    eLpNorm f p (volume.restrict (Ioo 0 T)) ≤ (N : ℝ≥0∞) ^ (p⁻¹).toReal * B := by
  set h' : ℝ := T / N with hh
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNT : (N : ℝ) * h' = T := mul_div_cancel₀ _ hNr.ne'
  set ν : Fin N → Measure ℝ := fun k =>
    volume.restrict (Ioo ((k : ℝ) * h') (((k : ℝ) + 1) * h')) with hν
  have hμ : volume.restrict (Ioo 0 T) ≤ Measure.sum ν := by
    have e1 : ν = fun k : Fin N => volume.restrict (Ioc ((k : ℝ) * h') (((k : ℝ) + 1) * h')) :=
      funext fun k => Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [e1]
    refine le_trans (Measure.restrict_mono ?_ le_rfl) Measure.restrict_iUnion_le
    rw [← hNT]
    exact Ioo_subset_Ioc_self.trans (paralin_Ioc_subset h' N)
  have hh0 : 0 ≤ h' := div_nonneg hT hNr.le
  have hmono : ∀ k, ν k ≤ volume.restrict (Ioo 0 T) := by
    intro k
    refine Measure.restrict_mono (Ioo_subset_Ioo (by positivity) ?_) le_rfl
    rw [← hNT]
    have hk : ((k : ℝ) + 1) ≤ N := by exact_mod_cast k.isLt
    exact mul_le_mul_of_nonneg_right hk hh0
  have hfk : ∀ k, AEStronglyMeasurable f (ν k) := fun k =>
    (hf.mono_measure (hmono k)).aestronglyMeasurable
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) := hf.aestronglyMeasurable
  by_cases hp' : p = ⊤
  · subst hp'
    rw [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul,
      eLpNorm_exponent_top hfm]
    refine essSup_le_of_ae_le _ (ae_mono hμ (Measure.ae_sum_iff.2 fun k => ?_))
    have hk := h k
    rw [eLpNorm_exponent_top (hfk k)] at hk
    filter_upwards [eNorm_ae_le_eLpNormEssSup f (ν k)] with t ht
    exact ht.trans hk
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp'
    have hpow : ∀ μ : Measure ℝ, AEStronglyMeasurable f μ →
        eLpNorm f p μ ^ p.toReal = ∫⁻ t, f t ^ p.toReal ∂μ := by
      intro μ hμf
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' hμf, one_div,
        ENNReal.rpow_inv_rpow hr.ne']
      rfl
    have hsum : eLpNorm f p (volume.restrict (Ioo 0 T)) ^ p.toReal ≤
        (N : ℝ≥0∞) * B ^ p.toReal := by
      rw [hpow _ hfm]
      refine (lintegral_mono' hμ le_rfl).trans ?_
      rw [lintegral_sum_measure, tsum_fintype]
      calc ∑ k, ∫⁻ t, f t ^ p.toReal ∂(ν k) ≤ ∑ _k : Fin N, B ^ p.toReal :=
            Finset.sum_le_sum fun k _ => by
              rw [← hpow _ (hfk k)]
              exact ENNReal.rpow_le_rpow (h k) hr.le
        _ = (N : ℝ≥0∞) * B ^ p.toReal := by simp
    have h2 := ENNReal.rpow_le_rpow hsum (inv_nonneg.2 hr.le)
    rw [ENNReal.rpow_rpow_inv hr.ne', ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le),
      ENNReal.rpow_rpow_inv hr.ne'] at h2
    rwa [ENNReal.toReal_inv]

end Magnetic
