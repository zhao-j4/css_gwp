module

public import css_gwp.Caloric.TraceMap.Gradient
import css_gwp.Caloric.TraceMap.Integral
import css_gwp.Caloric.TraceMap.Tools
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Caloric.ScalarData
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The caloric trace map

`phi_trace`, `phi_diff` (see `css_gwp.Caloric.TraceMap.Basic`), `covD_diff_le`, `covD_diff_log`
(see `css_gwp.Caloric.TraceMap.Gradient`), and the estimate of the covariant gradient at `s = 0`,
`covD_diff_trace`, which uses almost orthogonality.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### The trace at `s = 0` -/

/-- Covariant gradient difference at `s = 0`. -/
theorem covD_diff_trace {lam S : ℝ} (hlam : 0 < lam) : ∃ C : ℝ≥0, ∀ (X X' : FEConfig)
    (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' →
    distDφ X X' ≤
      C * (distA X X' + jetDiff A A' 1 2 φ φ' S +
        ∑ m ∈ Finset.range 3,
          scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ')) := by
  obtain ⟨C, hC⟩ := covD_diff_le
  obtain ⟨K, hK⟩ := eLpNorm_integral_covLap_le (S := S) hlam
  refine ⟨2 * (C * (2 * K + 2)), fun X X' A A' φ φ' hX hX' => ?_⟩
  obtain ⟨hS, -⟩ := IsSmoothExt.basic hlam hX
  set D := distA X X' with hD
  set J := jetDiff A A' 1 2 φ φ' S with hJ
  set N := ∑ m ∈ Finset.range 3,
    scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') with hN
  set B : ℝ≥0∞ := ((C * (2 * K + 2) : ℝ≥0) : ℝ≥0∞) * (D + J + N) with hB
  have hpos : ∀ s ∈ Ioo 0 S, jetDiff A A' 1 2 φ φ' s ≤ B := by
    intro s hs
    have hsup : (⨆ σ ∈ Ico s S, ∑ j, eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
        (covLap A ex (covD A (ex j) φ) (r, x) - covLap A' ex (covD A' (ex j) φ') (r, x)))
          2 volume) ≤ (2 * K : ℝ≥0) * (D + N) := by
      refine iSup₂_le fun σ hσ => ?_
      have hσ' : σ ∈ Ioo 0 S := ⟨hs.1.trans_le hσ.1, hσ.2⟩
      have h1 : ∀ j : Fin 2, eLpNorm (fun x : Plane => ∫ r in Ioo σ S,
          (covLap A ex (covD A (ex j) φ) (r, x) - covLap A' ex (covD A' (ex j) φ') (r, x)))
            2 volume ≤ K * (D + N) := by
        intro j
        refine le_trans (le_of_eq ?_) (hK X X' A A' φ φ' hX hX' σ hσ' j)
        simp only [intervalIntegral.integral_of_le hσ.2.le, integral_Ioc_eq_integral_Ioo]
      refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
      rw [Fin.sum_univ_two]
      push_cast
      ring
    refine (hC lam S X X' A A' φ φ' s hlam hX hX' ⟨hs.1, hs.2.le⟩).trans ?_
    have hFD := eLpNorm_F_sub_le X X'
    rw [hB, ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (add_le_add (add_le_add le_rfl hsup) hFD).trans ?_
    rw [← hJ, ← hD]
    have h2 : ((2 * K + 2 : ℝ≥0) : ℝ≥0∞) * (D + J + N) =
        (J + (2 * K : ℝ≥0) * (D + N) + D) + ((2 * K : ℝ≥0) * J + J + D + 2 * N) := by
      push_cast
      ring
    rw [h2]
    exact le_self_add
  have h := hX.toFlow
  have h' := hX'.toFlow
  have hj : ∀ j, eLpNorm (fun x => X.Dφ j x - X'.Dφ j x) 2 volume ≤ B := by
    intro j
    have hm : AEStronglyMeasurable (X.Dφ j) volume := (X.memLp_Dφ j).aestronglyMeasurable
    have hm' : AEStronglyMeasurable (X'.Dφ j) volume := (X'.memLp_Dφ j).aestronglyMeasurable
    refine eLpNorm_two_le_of_forall_closedBall (hm.sub hm') fun n => ?_
    set Kb := Metric.closedBall (0 : Plane) n with hKb
    have hKc : IsCompact Kb := isCompact_closedBall _ _
    have hlim : Tendsto (fun s => eLpNorm (fun x => covD A (ex j) φ (s, x) - X.Dφ j x) 2
        (volume.restrict Kb) +
        eLpNorm (fun x => covD A' (ex j) φ' (s, x) - X'.Dφ j x) 2 (volume.restrict Kb) + B)
        (𝓝[>] 0) (𝓝 B) := by
      have := ((h.trace_Dφ j Kb hKc).add (h'.trace_Dφ j Kb hKc)).add_const B
      simpa using this
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    have hc : Continuous fun x : Plane => covD A (ex j) φ (s, x) :=
      continuous_slice_of_continuousOn_slab
        (contDiffOn_covD (isOpen_slab S) h.ym.smooth h.smooth (ex j)).continuousOn hs
    have hc' : Continuous fun x : Plane => covD A' (ex j) φ' (s, x) :=
      continuous_slice_of_continuousOn_slab
        (contDiffOn_covD (isOpen_slab S) h'.ym.smooth h'.smooth (ex j)).continuousOn hs
    have he : (fun x => X.Dφ j x - X'.Dφ j x) =
        (((fun x => covD A' (ex j) φ' (s, x) - X'.Dφ j x) -
          fun x => covD A (ex j) φ (s, x) - X.Dφ j x) +
          fun x => covD A (ex j) φ (s, x) - covD A' (ex j) φ' (s, x)) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    change eLpNorm (fun x => X.Dφ j x - X'.Dφ j x) 2 (volume.restrict Kb) ≤ _
    rw [he]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · rw [add_comm]
      exact eLpNorm_sub_le one_le_two
    · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_trans ?_ (hpos s hs))
      rw [jetDiff_one]
      exact Finset.single_le_sum (f := fun j => eLpNorm (fun x : Plane =>
        covD A (ex j) φ (s, x) - covD A' (ex j) φ' (s, x)) 2 volume) (fun _ _ => zero_le)
        (Finset.mem_univ j)
  unfold distDφ
  refine (Finset.sum_le_sum fun j _ => hj j).trans_eq ?_
  rw [Fin.sum_univ_two, hB]
  push_cast
  ring

end Magnetic
