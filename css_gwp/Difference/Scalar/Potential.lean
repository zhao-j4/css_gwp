module

public import css_gwp.Gauge.Defs
public import css_gwp.Picard.Defs
import css_gwp.Gauge.Bounds.CfBound
import css_gwp.Gauge.Bounds.DfBound
import css_gwp.Gauge.Potentials.Decomp
import css_gwp.Energy.Shift
import css_gwp.Picard.Growth.Terms

/-!
# The `L⁴` bound for the magnetic potential in caloric-temporal gauge

In caloric-temporal gauge with Coulomb data, `‖A_x(t, s)‖_{L⁴} ≤ K (1 + t)`: the divergence free
part is bounded by (7.7) and the curl free part grows linearly by (7.8).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `‖u‖_{L⁴} ≤ M` if `‖u‖_{L^∞} ≤ M` and `‖u‖_{L²} ≤ M`. -/
theorem eLpNorm_four_le_of_two_top {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {u : α → F} (hu : AEStronglyMeasurable u μ) {M : ℝ≥0∞}
    (h2 : eLpNorm u 2 μ ≤ M) (htop : eLpNorm u ⊤ μ ≤ M) : eLpNorm u 4 μ ≤ M := by
  have key : ∀ (p : ℝ≥0) (v : α → F), AEStronglyMeasurable v μ → p ≠ 0 →
      eLpNorm v p μ ^ (p : ℝ) = ∫⁻ x, ‖v x‖ₑ ^ (p : ℝ) ∂μ := fun p v hv hp => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.coe_ne_top hv,
      ENNReal.coe_toReal, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by simpa using hp),
      ENNReal.rpow_one]
  have h4 := key 4 u hu (by norm_num)
  have h2' := key 2 u hu two_ne_zero
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h4 h2'
  have hle : eLpNorm u 4 μ ^ (4 : ℝ) ≤ M ^ (4 : ℝ) := by
    have hae : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ M := by
      rw [eLpNorm_exponent_top hu] at htop
      exact (ENNReal.ae_le_essSup fun x => ‖u x‖ₑ).mono fun x hx => hx.trans htop
    rw [h4]
    calc ∫⁻ x, ‖u x‖ₑ ^ (4 : ℝ) ∂μ ≤ ∫⁻ x, M ^ (2 : ℝ) * ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
          refine lintegral_mono_ae (hae.mono fun x hx => ?_)
          rw [show (4 : ℝ) = 2 + 2 by norm_num,
            ENNReal.rpow_add_of_nonneg _ _ zero_le_two zero_le_two]
          exact mul_le_mul' (ENNReal.rpow_le_rpow hx zero_le_two) le_rfl
      _ = M ^ (2 : ℝ) * eLpNorm u 2 μ ^ (2 : ℝ) := by
          rw [h2', lintegral_const_mul'' _ (hu.eNorm.pow_const _)]
      _ ≤ M ^ (2 : ℝ) * M ^ (2 : ℝ) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h2 zero_le_two)
      _ = M ^ (4 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_two zero_le_two]
          norm_num
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 4)).1 hle

/-- In caloric-temporal gauge with Coulomb data,
`∑_k ‖A_k(t, s)‖_{L⁴} ≤ K (1 + t)`. -/
theorem exists_eLpNorm_four_pot_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ≥0,
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t s : ℝ),
    IsSmoothDP lam T S A φ X → IsCaloricTemporal T S A → (∀ x, A.divX 0 S x = 0) →
    t ∈ Ioo 0 T → s ∈ Icc 0 S →
    ∑ k, eLpNorm (A.pot t s k) 4 volume ≤ K * ENNReal.ofReal (1 + t) := by
  obtain ⟨Kd, hKd⟩ := df_bound hlam hS
  obtain ⟨K1, hK1⟩ := cf_bound hlam hS 2
  obtain ⟨Ct, hCt⟩ := Growth.eLpNorm_top_le
  refine ⟨Kd + 2 * ((1 + Ct) * K1), fun T A φ X t s h0 hA0 hdiv ht hs => ?_⟩
  have h := h0.mono_time ht.1 ht.2.le
  have hsub : dboxClosed t S ⊆ dboxClosed T S :=
    prod_mono Subset.rfl (prod_mono (Icc_subset_Icc_right ht.2.le) Subset.rfl)
  have hA : IsCaloricTemporal t S A :=
    ⟨fun z hz => hA0.caloric z (hsub hz),
      fun r hr x => hA0.temporal r (Icc_subset_Icc_right ht.2.le hr) x⟩
  have htI : t ∈ Icc 0 t := right_mem_Icc.2 ht.1.le
  obtain ⟨B, C, hBC⟩ := h.exists_potentialDecomp ht.1 hS hA.caloric
  set τ : ℝ≥0∞ := ENNReal.ofReal (1 + t) with hτ
  have hτ1 : 1 ≤ τ := ENNReal.one_le_ofReal.2 (by linarith [ht.1])
  have hBs : ∀ k, ContDiff ℝ ∞ (dslice (B k) t s) := fun k =>
    contDiff_slice_box (hBC.smooth_df k) hs htI
  have hCs : ∀ k, ContDiff ℝ ∞ (dslice (C k) t s) := fun k =>
    contDiff_slice_box (hBC.smooth_cf k) hs htI
  have hAs : ∀ k, ContDiff ℝ ∞ (A.pot t s k) := fun k =>
    contDiff_slice_box (h.smooth_A.clm_apply (contDiffOn_const (c := dx k))) hs htI
  have hsum : ∀ k, A.pot t s k = dslice (B k) t s + dslice (C k) t s := fun k =>
    ((hAs k).continuous.ae_eq_iff_eq volume ((hBs k).continuous.add (hCs k).continuous)).1
      ((hBC.helmholtz t htI s hs).add k)
  have hC4 : ∀ k, eLpNorm (dslice (C k) t s) 4 volume ≤ (1 + Ct) * (K1 * τ) := by
    intro k
    have hH : hNorm 2 (dslice (C k) t s) ≤ K1 * τ :=
      (Finset.single_le_sum (f := fun k => hNorm 2 (dslice (C k) t s)) (fun _ _ => zero_le)
        (Finset.mem_univ k)).trans ((hK1 t A φ X B C t s ht.1 h hA hdiv hBC htI hs).trans
          (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))))
    have hfin : hNorm 2 (dslice (C k) t s) < ⊤ :=
      hH.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
    have hsum3 : hNorm 2 (dslice (C k) t s) = gradNorm 0 2 (dslice (C k) t s) +
        gradNorm 1 2 (dslice (C k) t s) + gradNorm 2 2 (dslice (C k) t s) := by
      simp [hNorm, Finset.sum_range_succ]
    have h2 : eLpNorm (dslice (C k) t s) 2 volume ≤ (1 + Ct) * (K1 * τ) := by
      have e : gradNorm 0 2 (dslice (C k) t s) = eLpNorm (dslice (C k) t s) 2 volume := by
        simp [gradNorm]
      rw [← e]
      refine le_trans ?_ (le_mul_of_one_le_left' le_self_add)
      refine le_trans ?_ hH
      rw [hsum3]
      exact le_self_add.trans le_self_add
    have htop : eLpNorm (dslice (C k) t s) ⊤ volume ≤ (1 + Ct) * (K1 * τ) := by
      refine (hCt _ (hCs k) hfin).trans (mul_le_mul' le_add_self ?_)
      rw [← hsum3]
      exact hH
    exact eLpNorm_four_le_of_two_top (hCs k).continuous.aestronglyMeasurable h2 htop
  have hB := le_self_add.trans (hKd t A φ X B C t s ht.1 h hA.caloric hBC htI hs)
  calc ∑ k, eLpNorm (A.pot t s k) 4 volume
      ≤ ∑ k, (eLpNorm (dslice (B k) t s) 4 volume + eLpNorm (dslice (C k) t s) 4 volume) :=
        Finset.sum_le_sum fun k _ => by
          rw [hsum k]
          exact eLpNorm_add_le (by norm_num)
    _ ≤ Kd + 2 * ((1 + Ct) * (K1 * τ)) := by
        rw [Finset.sum_add_distrib]
        refine add_le_add hB ((Finset.sum_le_sum fun k _ => hC4 k).trans_eq ?_)
        rw [Fin.sum_univ_two, two_mul]
    _ ≤ ((Kd + 2 * ((1 + Ct) * K1) : ℝ≥0) : ℝ≥0∞) * τ := by
        have e : ((Kd + 2 * ((1 + Ct) * K1) : ℝ≥0) : ℝ≥0∞) = Kd + 2 * ((1 + Ct) * K1) := by
          push_cast
          ring
        rw [e, add_mul (Kd : ℝ≥0∞)]
        refine add_le_add (le_mul_of_one_le_right' hτ1) (le_of_eq ?_)
        ring

end Magnetic
