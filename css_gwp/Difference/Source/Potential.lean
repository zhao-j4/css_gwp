module

public import css_gwp.Gauge.Defs
public import css_gwp.Paradifferential.Defs
import css_gwp.Gauge.Bounds.CfBound
import css_gwp.Gauge.Bounds.DfBound
import css_gwp.Gauge.Potentials
import css_gwp.Picard.Growth.Terms
import css_gwp.Energy.Shift

/-!
# Section 10: the linear growth of the magnetic potential in `L⁴`

`‖A_x(t, 0)‖_{L⁴} ≤ C (1 + t)` for a smooth solution in caloric-temporal gauge with initial data in
Coulomb gauge.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `‖f‖₄ ≤ max ‖f‖₂ ‖f‖_∞`. -/
private theorem eLpNorm_four_le_max {f : Plane → ℝ} (hf : Continuous f) {B : ℝ≥0∞}
    (h2 : eLpNorm f 2 volume ≤ B) (ht : eLpNorm f ⊤ volume ≤ B) : eLpNorm f 4 volume ≤ B := by
  have h1 : eLpNorm (fun x => f x * f x) 2 volume ≤ eLpNorm f ⊤ volume * eLpNorm f 2 volume :=
    eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (r := 2) hf.aestronglyMeasurable
      hf.aestronglyMeasurable
  have h3 : eLpNorm (fun x => f x * f x) 2 volume = eLpNorm f 4 volume ^ 2 := by
    have key := eLpNorm_norm_rpow (μ := volume) (p := 2) (q := 2) f hf.aestronglyMeasurable
      two_pos
    have e1 : (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 := by
      rw [ENNReal.ofReal_ofNat]
      norm_num
    rw [e1] at key
    have e2 : eLpNorm (fun x => ‖f x‖ ^ (2 : ℝ)) 2 volume =
        eLpNorm (fun x => f x * f x) 2 volume :=
      eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (Eventually.of_forall fun x => by
        rw [Real.rpow_two, sq, norm_mul, norm_mul, norm_norm])
    rw [← e2, key, ENNReal.rpow_two]
  have h4 : eLpNorm f 4 volume ^ 2 ≤ B ^ 2 := by
    rw [← h3, sq B]
    exact h1.trans (mul_le_mul' ht h2)
  exact (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 h4

/-- **Linear growth of the potential**: `‖A_x(t, 0)‖_{L⁴} ≤ C (1 + t)`. -/
theorem exists_pot_four_le_time {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ≥0,
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t : ℝ),
    IsSmoothDP lam T S A φ X → IsCaloricTemporal T S A → (∀ x, A.divX 0 S x = 0) →
    t ∈ Ioo 0 T →
    ∑ k, eLpNorm ((X t 0).a k) 4 volume ≤ K * ENNReal.ofReal (1 + t) := by
  obtain ⟨Kd, hd⟩ := df_bound hlam hS
  obtain ⟨Kc, hc⟩ := cf_bound hlam hS 3
  obtain ⟨Ct, hCt⟩ := Growth.eLpNorm_top_le
  refine ⟨Kd + 2 * ((1 + Ct) * Kc), fun T A φ X t h hA hdiv ht => ?_⟩
  have h' : IsSmoothDP lam t S A φ X := h.mono_time ht.1 ht.2.le
  have hsub : dboxClosed t S ⊆ dboxClosed T S :=
    prod_mono Subset.rfl (prod_mono (Icc_subset_Icc_right ht.2.le) Subset.rfl)
  have hA' : IsCaloricTemporal t S A :=
    ⟨fun z hz => hA.caloric z (hsub hz),
      fun r hr x => hA.temporal r (Icc_subset_Icc_right ht.2.le hr) x⟩
  obtain ⟨B, C, hBC⟩ := h'.exists_potentialDecomp ht.1 hS hA'.caloric
  have htI : t ∈ Icc 0 t := right_mem_Icc.2 ht.1.le
  have h0I : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
  have hBs : ∀ k, ContDiff ℝ ∞ (dslice (B k) t 0) := fun k =>
    contDiff_slice_box (hBC.smooth_df k) h0I htI
  have hCs : ∀ k, ContDiff ℝ ∞ (dslice (C k) t 0) := fun k =>
    contDiff_slice_box (hBC.smooth_cf k) h0I htI
  have hAs : ∀ k, ContDiff ℝ ∞ (A.pot t 0 k) := fun k =>
    contDiff_slice_box (h'.smooth_A.clm_apply (contDiffOn_const (c := dx k))) h0I htI
  have hsum : ∀ k, A.pot t 0 k = fun x => dslice (B k) t 0 x + dslice (C k) t 0 x := fun k =>
    ((hAs k).continuous.ae_eq_iff_eq volume ((hBs k).continuous.add (hCs k).continuous)).1
      ((hBC.helmholtz t htI 0 h0I).add k)
  have hBb : ∑ k, eLpNorm (dslice (B k) t 0) 4 volume ≤ Kd :=
    le_self_add.trans (hd t A φ X B C t 0 ht.1 h' hA'.caloric hBC htI h0I)
  have hCb := hc t A φ X B C t 0 ht.1 h' hA' hdiv hBC htI h0I
  have hC4 : ∀ k, eLpNorm (dslice (C k) t 0) 4 volume ≤
      ((1 + Ct) * Kc : ℝ≥0) * ENNReal.ofReal (1 + t) := by
    intro k
    set u := dslice (C k) t 0 with hu
    have h3 : hNorm 3 u ≤ Kc * ENNReal.ofReal t :=
      (Finset.single_le_sum (f := fun k => hNorm 3 (dslice (C k) t 0)) (fun _ _ => zero_le)
        (Finset.mem_univ k)).trans hCb
    have hfin : (Kc : ℝ≥0∞) * ENNReal.ofReal t < ⊤ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    have h2 : hNorm 2 u ≤ Kc * ENNReal.ofReal t :=
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by norm_num))).trans h3
    have e2 : hNorm 2 u = gradNorm 0 2 u + gradNorm 1 2 u + gradNorm 2 2 u := by
      simp [hNorm, Finset.sum_range_succ]
    have htop : eLpNorm u ⊤ volume ≤ Ct * (Kc * ENNReal.ofReal t) := by
      refine (hCt u (hCs k) (h2.trans_lt hfin)).trans (mul_le_mul' le_rfl ?_)
      rw [← e2]
      exact h2
    have h0 : eLpNorm u 2 volume ≤ Kc * ENNReal.ofReal t := by
      refine le_trans ?_ h2
      rw [e2]
      refine le_trans (le_of_eq ?_) (le_self_add.trans le_self_add)
      simp [gradNorm]
    have htt : ENNReal.ofReal t ≤ ENNReal.ofReal (1 + t) := ENNReal.ofReal_le_ofReal (by linarith)
    refine eLpNorm_four_le_max (hCs k).continuous ?_ ?_
    · refine h0.trans (mul_le_mul' (ENNReal.coe_le_coe.2 ?_) htt)
      exact le_mul_of_one_le_left (zero_le (a := Kc)) le_self_add
    · refine htop.trans ?_
      rw [← mul_assoc, ← ENNReal.coe_mul]
      exact mul_le_mul' (ENNReal.coe_le_coe.2 (mul_le_mul' le_add_self le_rfl)) htt
  have ha : ∀ k, (X t 0).a k = A.pot t 0 k := fun k =>
    h.slice_a t (Ioo_subset_Icc_self ht) 0 h0I k
  have hk : ∀ k, eLpNorm ((X t 0).a k) 4 volume ≤ eLpNorm (dslice (B k) t 0) 4 volume +
      ((1 + Ct) * Kc : ℝ≥0) * ENNReal.ofReal (1 + t) := by
    intro k
    rw [ha, hsum]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl (hC4 k))
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1t : 1 ≤ ENNReal.ofReal (1 + t) := ENNReal.one_le_ofReal.2 (by linarith [ht.1])
  have e : ((Kd + 2 * ((1 + Ct) * Kc) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + t) =
      Kd * ENNReal.ofReal (1 + t) + 2 * (((1 + Ct) * Kc : ℝ≥0) * ENNReal.ofReal (1 + t)) := by
    push_cast
    ring
  rw [e, Nat.cast_ofNat]
  exact add_le_add (hBb.trans (le_mul_of_one_le_right' h1t)) le_rfl

end Magnetic
