module

public import css_gwp.Energy.Defs
import css_gwp.Energy.Envelope
import css_gwp.Energy.Control.Pointwise
import css_gwp.Energy.Control.Time
import css_gwp.Tension.Main.Slices
import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Paradifferential.Box.Slices
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Prod
import css_gwp.Energy.Control

/-!
# Section 11: the tail of the heat-time integral of `∂_sφ`

In caloric gauge `∂_sφ = 𝐃^l𝐃_lφ`. Its integral over `(0, r)` is small in `L²_t L^∞_x`, uniformly
for solutions with a common envelope. The argument is the one of the control parameter bound
(`css_gwp.Energy.Control`), with `r` in place of the upper limit.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

public section

/-- The integral of `‖∂_sφ‖` over `(0, r)` is bounded by `I(t)`, with `‖I‖_{L²_t}` small for small
`r`. -/
theorem scalar_heat_tail {lam S : ℝ} (hS : 0 < S) (K C₁ : ℝ≥0) :
    ∃ (C : ℝ≥0) (w : ℝ → ℝ≥0∞), ∫⁻ s in Ioo 0 (S / 2), w s ≠ ⊤ ∧
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞), 0 < T →
    IsSmoothDP lam T S A φ X → (∀ z ∈ dboxClosed T S, A z ds = 0) →
    IsPathEnvelope K lam S (X 0 0) (A.slice 0) (dslice φ 0) c →
    (∀ s ∈ Ioc 0 S, ∑ m ∈ Finset.range 2,
      hessMixed (Ioo 0 T) 4 4 (1 / 8 - 1 / 2) m A φ s ≤ C₁ * c s) →
    ∀ r ∈ Ioc 0 (S / 2), ∃ I : ℝ → ℝ≥0∞, Measurable I ∧
      ∫⁻ t in Ioo 0 T, I t ^ 2 ≤
        ENNReal.ofReal T ^ (1 / 2 : ℝ) * (∫⁻ s in Ioo 0 r, w s) ^ 2 ∧
      ∀ t ∈ Ioo 0 T, ∀ x : Plane, ∃ m : ℝ → ℝ, Continuous m ∧
        (∀ s ∈ Ioo 0 r, ∃ f' : ℂ, HasDerivAt (fun s => φ (s, (t, x))) f' s ∧ ‖f'‖ ≤ m s) ∧
        ContinuousOn (fun s => φ (s, (t, x))) (Icc 0 r) ∧
        ∫⁻ s in Ioo 0 r, ENNReal.ofReal (m s) ≤ C * I t := by
  obtain ⟨C, hC⟩ := control_hessian_le
  obtain ⟨D, hD⟩ := control_weights (lam := lam) hS K C₁
  set w : ℝ → ℝ≥0∞ := fun s => D * ENNReal.ofReal (s ^ (-(7 / 8 + 1 / 1000) : ℝ)) with hw
  have hwm : Measurable w := by fun_prop
  have hWt : ∫⁻ s in Ioo 0 (S / 2), w s ≠ ⊤ := by
    have h1 : IntegrableOn (fun s : ℝ => s ^ (-(7 / 8 + 1 / 1000) : ℝ)) (Ioo 0 (S / 2)) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos hS)).2 (by norm_num)
    rw [hw, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top h1.lintegral_lt_top.ne
  refine ⟨C, w, hWt, fun T A φ X c hT h hA henv hstr r hr => ?_⟩
  have hhalf : S / 2 ≤ S := half_le_self hS.le
  have hrS : r ≤ S := hr.2.trans hhalf
  set I : ℝ → ℝ≥0∞ := fun t => ∫⁻ s in Ioo 0 r,
    (controlN T S A φ 2 s t * controlN T S A φ 3 s t) ^ (1 / 2 : ℝ) with hI
  have hIm : Measurable I := by
    have h1 : Measurable fun z : ℝ × ℝ =>
        (controlN T S A φ 2 z.2 z.1 * controlN T S A φ 3 z.2 z.1) ^ (1 / 2 : ℝ) :=
      (((control_N_measurable hT hS h 2).comp measurable_swap).mul
        ((control_N_measurable hT hS h 3).comp measurable_swap)).pow_const _
    exact h1.lintegral_prod_right'
  refine ⟨I, hIm, control_time measurableSet_Ioo (control_N_measurable hT hS h 2)
    (control_N_measurable hT hS h 3) hwm (fun s hs => hD T A φ X c hT h henv hstr s
      ⟨hs.1, hs.2.trans_le hr.2⟩), fun t ht x => ?_⟩
  set m : ℝ → ℝ := fun s => ‖∑ l : Fin 2, boxDs T S A [l, l] φ (controlClamp T S ((s, t), x))‖
    with hm
  have hmc : Continuous m := by
    refine (continuous_finsetSum _ fun l _ => ?_).norm
    exact (control_clamp_continuous hT hS h [l, l]).comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  refine ⟨m, hmc, fun s hs => ?_, ?_, ?_⟩
  · have hsS : s ∈ Ioo 0 S := ⟨hs.1, hs.2.trans_le hrS⟩
    have hz : ((s, (t, x)) : DSpace) ∈ dbox T S := ⟨hsS, ht, mem_univ _⟩
    have hd := ((h.smooth_φ.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun r : ℝ => ((r, (t, x)) : DSpace)) ds s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s ((t, x) : HPlane))
    refine ⟨_, hd.comp_hasDerivAt s hc, le_of_eq ?_⟩
    have h1 := covD_ds_eq_sum_boxDs h hz
    unfold covD at h1
    rw [hA _ ⟨Ioo_subset_Icc_self hsS, Ioo_subset_Icc_self ht, mem_univ _⟩] at h1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero] at h1
    rw [h1, hm]
    dsimp only
    rw [control_clamp_of_mem (Ioo_subset_Icc_self hsS) ht]
  · exact h.smooth_φ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨⟨hs.1, hs.2.trans hrS⟩, Ioo_subset_Icc_self ht, mem_univ _⟩
  · have hbound : ∀ s ∈ Ioo 0 r, ENNReal.ofReal (m s) ≤
        C * (controlN T S A φ 2 s t * controlN T S A φ 3 s t) ^ (1 / 2 : ℝ) := fun s hs =>
      hC lam T S A φ X hT hS h s ⟨hs.1.le, hs.2.le.trans hrS⟩ t ht x
    rw [hI, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact setLIntegral_mono' measurableSet_Ioo hbound

end

end Magnetic
