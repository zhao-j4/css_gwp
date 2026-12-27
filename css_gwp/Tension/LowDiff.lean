module

public import css_gwp.Tension.LowDiff.Source
public import css_gwp.Tension.HighDiff.Basic
public import css_gwp.Tension.HeatTools.DuhamelNorm
public import css_gwp.Tension.HeatTools.Source
public import css_gwp.Caloric.MagneticDiff
public import css_gwp.Caloric.TraceMap.Basic

/-!
# Section 6: the difference of the lower order terms

The difference `δLOT` of the lower order terms of the Ampère tension fields of two caloric
extensions is bounded by `dist_{𝓔⁰([0, S])}`, both in `L^∞_s` and in `L²_{ds/s}` with weight
`s^{1/2}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open LowDiffAux

/-- `∫₀^s (s-r)^{-1/4} r^{-13/16} (d + g(r)) dr ≤ 20 s^{-1/16} d` if `‖g‖_{L²_{ds/s}} ≤ d`. -/
private lemma lintegral_low_le {S s : ℝ} (hs : 0 < s) (hsS : s ≤ S) {d : ℝ≥0∞} {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioo 0 S))) (hgd : scaleNorm (Ioo 0 S) 2 g ≤ d) :
    ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 4) : ℝ)) * (lowWt r ^ 13 * (d + g r)) ≤
      20 * ENNReal.ofReal (s ^ (-(1 / 16) : ℝ)) * d := by
  have hs2 : 0 < s / 2 := by positivity
  set w : ℝ := (s / 2) ^ (-(1 / 16) : ℝ) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg hs2.le _
  have hws : w ≤ 2 * s ^ (-(1 / 16) : ℝ) := by
    rw [hw, Real.div_rpow hs.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      mul_comm, neg_neg]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs.le _)
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 16 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have h13 : ∀ r ∈ Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 4) : ℝ)) * lowWt r ^ 13 =
      ENNReal.ofReal ((s - r) ^ (-(1 / 4) : ℝ) * r ^ (-(13 / 16) : ℝ)) := by
    intro r hr
    rw [lowWt_pow hr.1, ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.2 hr.2.le) _)]
    norm_num
  have h1 : ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 4) : ℝ) * r ^ (-(13 / 16) : ℝ)) ≤
      ENNReal.ofReal (w * (20 / 3)) := by
    refine (lintegral_sub_rpow_mul_rpow_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hs).trans_eq ?_
    rw [hw]
    norm_num
  set H : ℝ → ℝ≥0∞ := (Iio s).indicator fun r =>
    ENNReal.ofReal ((s - r) ^ (-(1 / 4) : ℝ) * r ^ (3 / 16 : ℝ)) with hH
  have hHm : AEMeasurable H (volume.restrict (Ioo 0 S)) :=
    (Measurable.indicator (by fun_prop) measurableSet_Iio).aemeasurable
  have hHn : scaleNorm (Ioo 0 S) 2 H ≤ ENNReal.ofReal (w * (7 / 3)) := by
    have hsq : ∫⁻ r, H r ^ (2 : ℝ) ∂heatMeasure (Ioo 0 S) ≤
        ENNReal.ofReal ((w * (7 / 3)) ^ 2) := by
      rw [lintegral_heatMeasure (g := fun r => H r ^ (2 : ℝ)) (hHm.pow_const _)]
      have e : ∀ r ∈ Ioo 0 S, H r ^ (2 : ℝ) * ENNReal.ofReal r⁻¹ = (Iio s).indicator
          (fun r => ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ) * r ^ (-(5 / 8) : ℝ))) r := by
        intro r hr
        by_cases h : r ∈ Iio s
        · have h0 : 0 ≤ s - r := sub_nonneg.2 (le_of_lt h)
          rw [hH, indicator_of_mem h, indicator_of_mem h,
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg h0 _)
              (Real.rpow_nonneg hr.1.le _)) zero_le_two,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg h0 _)
              (Real.rpow_nonneg hr.1.le _)) _)]
          congr 1
          rw [Real.mul_rpow (Real.rpow_nonneg h0 _) (Real.rpow_nonneg hr.1.le _),
            ← Real.rpow_mul h0, ← Real.rpow_mul hr.1.le, mul_assoc, ← Real.rpow_neg_one r,
            ← Real.rpow_add hr.1]
          norm_num
        · rw [hH, indicator_of_notMem h, indicator_of_notMem h,
            ENNReal.zero_rpow_of_pos two_pos, zero_mul]
      rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioo_inter_Iio, min_eq_right hsS]
      refine (lintegral_sub_rpow_mul_rpow_le (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hs).trans (ENNReal.ofReal_le_ofReal ?_)
      have e2 : (s / 2) ^ (1 - 1 / 2 - 5 / 8 : ℝ) = w ^ 2 := by
        rw [hw, ← Real.rpow_mul_natCast hs2.le]
        norm_num
      rw [e2, mul_pow]
      exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)
    rw [scaleNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hHm.mono_ac (heatMeasure_absolutelyContinuous _)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self]
    refine (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (mul_nonneg hw0 (by norm_num))]
  have h2 : ∫⁻ r in Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 4) : ℝ)) *
      (lowWt r ^ 13 * g r) ≤ d * ENNReal.ofReal (w * (7 / 3)) := by
    have e : ∀ r ∈ Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 4) : ℝ)) * (lowWt r ^ 13 * g r) =
        g r * H r * ENNReal.ofReal r⁻¹ := by
      intro r hr
      have h0 : 0 ≤ (s - r) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (sub_nonneg.2 hr.2.le) _
      have e1 : r ^ (-(13 / 16) : ℝ) = r ^ (3 / 16 : ℝ) * r⁻¹ := by
        rw [← Real.rpow_neg_one r, ← Real.rpow_add hr.1]
        norm_num
      rw [← mul_assoc, h13 r hr, hH, indicator_of_mem (show r ∈ Iio s from hr.2), mul_assoc (g r),
        ← ENNReal.ofReal_mul (mul_nonneg h0 (Real.rpow_nonneg hr.1.le _)), mul_comm (g r), e1,
        mul_assoc]
    rw [setLIntegral_congr_fun measurableSet_Ioo e]
    exact (lintegral_mul_le_scaleNorm_two hsS hg hHm).trans (mul_le_mul' hgd hHn)
  have e : ∀ r ∈ Ioo 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 4) : ℝ)) * (lowWt r ^ 13 * (d + g r)) =
      ENNReal.ofReal ((s - r) ^ (-(1 / 4) : ℝ) * r ^ (-(13 / 16) : ℝ)) * d +
        ENNReal.ofReal ((s - r) ^ (-(1 / 4) : ℝ)) * (lowWt r ^ 13 * g r) := by
    intro r hr
    rw [mul_add, mul_add, ← mul_assoc _ (lowWt r ^ 13) d, h13 r hr]
  rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_add_left (by fun_prop),
    lintegral_mul_const _ (by fun_prop)]
  refine (add_le_add (mul_le_mul' h1 le_rfl) h2).trans ?_
  rw [mul_comm d, ← add_mul, ← ENNReal.ofReal_add (mul_nonneg hw0 (by norm_num))
    (mul_nonneg hw0 (by norm_num)), ← ENNReal.ofReal_ofNat 20,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  linarith only [hws, hw0]

/-- `1 + log^{1/2}(S/r) ≤ 4 r^{-1/16}` for `0 < r ≤ S ≤ 1`. -/
private lemma low_log_le {S r : ℝ} (hr : 0 < r) (hrS : r ≤ S) (hS1 : S ≤ 1) :
    1 + Real.log (S / r) ^ (1 / 2 : ℝ) ≤ 4 * r ^ (-(1 / 16) : ℝ) := by
  have h1 : 1 ≤ S / r := (one_le_div hr).2 hrS
  have h0 : 0 ≤ S / r := zero_le_one.trans h1
  set x : ℝ := (S / r) ^ (1 / 16 : ℝ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow h1 (by norm_num)
  have hx2 : (S / r) ^ (1 / 8 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_mul_natCast h0]
    norm_num
  have hlog : Real.log (S / r) ≤ 8 * x ^ 2 := by
    have := Real.log_le_rpow_div h0 (ε := 1 / 8) (by norm_num)
    rw [hx2] at this
    linarith only [this]
  have h2 : Real.log (S / r) ^ (1 / 2 : ℝ) ≤ 3 * x := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    nlinarith only [hlog, sq_nonneg x]
  have h3 : x ≤ r ^ (-(1 / 16) : ℝ) := by
    rw [hx, Real.rpow_neg hr.le, ← Real.inv_rpow hr.le]
    refine Real.rpow_le_rpow h0 ?_ (by norm_num)
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hr.le) hS1
  linarith only [h2, h3, hx1]

/-- **The difference of the lower order terms** `δLOT` of two caloric extensions (the estimate for
the lower order part of `δ Amp` in Section 6 of the paper):
`‖s^{1/2} δLOT(s)‖_{L^∞_s L²_x ∩ L²_{ds/s} L²_x} ≤ C dist_{𝓔⁰([0, S])}`. -/
theorem core_low_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' →
    supNorm (Ioc 0 S) (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x : Plane => duhamel (fun w => (lowSource A φ j w : ℂ)) (s, x) -
          duhamel (fun w => (lowSource A' φ' j w : ℂ)) (s, x)) 2 volume) +
      scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x : Plane => duhamel (fun w => (lowSource A φ j w : ℂ)) (s, x) -
          duhamel (fun w => (lowSource A' φ' j w : ℂ)) (s, x)) 2 volume) ≤
      C * distE0 N M S X X' A A' φ φ' := by
  obtain ⟨K, hK⟩ := exists_lowBounds hlam hS
  obtain ⟨CF, hCF⟩ := magField_diff_weighted (S := S) hlam N M
  obtain ⟨Cdu, hdu⟩ := eLpNorm_duhamel_le
  set L : ℝ≥0 := 8 * (CF * K ^ 2 + 8 * K ^ 2 + K ^ 2) with hL
  set P : ℝ≥0 := 2 * (Cdu * (L * 20)) with hP
  refine ⟨3 * P + 1, fun X X' A A' φ φ' h h' => ?_⟩
  set d := distE0 N M S X X' A A' φ φ' with hd
  by_cases hdtop : d = ⊤
  · rw [hdtop, ENNReal.mul_top (by simp)]
    exact le_top
  have hS1 : S < 1 := (h.basic hlam).2.1
  -- a common longer interval
  obtain ⟨S1, hSS1, h1⟩ := h.exists_longer hlam
  obtain ⟨S2, hSS2, h2⟩ := h'.exists_longer hlam
  obtain ⟨T, hT, hf⟩ := h1.flow
  obtain ⟨T', hT', hf'⟩ := h2.flow
  set R := min (min S1 S2) 1 with hR
  have hSR : S < R := lt_min (lt_min hSS1 hSS2) hS1
  have hR0 : 0 < R := hS.trans hSR
  have hR1 : R ≤ S1 := (min_le_left _ _).trans (min_le_left _ _)
  have hR2 : R ≤ S2 := (min_le_left _ _).trans (min_le_right _ _)
  have hfR := hf.mono (hR1.trans hT.le)
  have hfR' := hf'.mono (hR2.trans hT'.le)
  have hAs := hfR.ym.smooth
  have hAs' := hfR'.ym.smooth
  have hφs := hfR.smooth
  have hφs' := hfR'.smooth
  have hB : ∀ r ∈ Ioo 0 R, LowBounds K A φ r := fun r hr =>
    hK S1 X A φ r hSS1.le h1 ⟨hr.1, hr.2.trans_le hR1⟩
  have hB' : ∀ r ∈ Ioo 0 R, LowBounds K A' φ' r := fun r hr =>
    hK S2 X' A' φ' r hSS2.le h2 ⟨hr.1, hr.2.trans_le hR2⟩
  set g : ℝ → ℝ≥0∞ := parNormDiff A A' 0 1 2 φ φ' with hg
  have hgm : AEMeasurable g (volume.restrict (Ioo 0 S)) :=
    (aemeasurable_parNormDiff hAs hAs' hφs hφs' _ _ _).mono_set (Ioo_subset_Ioo_right hSR.le)
  have hdist : ∀ m ∈ Finset.range (N + 2),
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (m + 1) 2 φ φ') ≤ d := by
    intro m hm
    refine le_trans (Finset.single_le_sum (f := fun m =>
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (m + 1) 2 φ φ')) (fun _ _ => zero_le) hm) ?_
    rw [hd]
    exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))
  have hgd : scaleNorm (Ioo 0 S) 2 g ≤ d := hdist 0 (by simp)
  have hdφ : eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume ≤ d := by
    rw [hd]
    exact le_add_self
  -- the difference of the sources at a fixed heat-time
  have hsrc : ∀ j, ∀ r ∈ Ioo 0 S, eLpNorm (fun x : Plane => (lowSource A φ j (r, x) : ℂ) -
      (lowSource A' φ' j (r, x) : ℂ)) (4 / 3) volume ≤ L * (lowWt r ^ 13 * (d + g r)) := by
    intro j r hr
    have hr0 := hr.1
    have hr1 : r ≤ 1 := (hr.2.trans hS1).le
    have hrR : r ∈ Ioo 0 R := ⟨hr0, hr.2.trans hSR⟩
    have hFd : eLpNorm (fun x : Plane => (magField A (r, x) : ℂ) - (magField A' (r, x) : ℂ))
        2 volume ≤ lowWt r ^ 2 * ((CF : ℝ≥0∞) * d) := by
      refine le_lowWt_pow_mul hr0 2 ?_
      have h3 := le_trans (le_iSup₂ (f := fun s (_ : s ∈ Ioc 0 S) =>
        ENNReal.ofReal (s ^ (1 / 8 : ℝ)) *
          eLpNorm (fun x : Plane => magField A (s, x) - magField A' (s, x)) 2 volume)
        r ⟨hr0, hr.2.le⟩) (hCF X X' A A' φ φ' h h')
      have e : ((2 : ℕ) : ℝ) / 16 = 1 / 8 := by norm_num
      have en : eLpNorm (fun x : Plane => (magField A (r, x) : ℂ) - (magField A' (r, x) : ℂ))
          2 volume = eLpNorm (fun x : Plane => magField A (r, x) - magField A' (r, x))
            2 volume := by
        have hc : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab R) →
            Continuous fun x : Plane => magField B (r, x) := fun B hB =>
          HighDiffAux.continuous_slice hrR (contDiffOn_curv (isOpen_slab R) hB _ _).continuousOn
        refine eLpNorm_congr_norm_ae
          ((Complex.continuous_ofReal.comp (hc A hAs)).sub
            (Complex.continuous_ofReal.comp (hc A' hAs'))).aestronglyMeasurable
          ((hc A hAs).sub (hc A' hAs')).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [← Complex.ofReal_sub, Complex.norm_real]
      rw [e, en]
      exact h3
    have hN : normL2Linf (fun x : Plane => φ (r, x) - φ' (r, x)) ≤ 4 * lowWt r * d := by
      refine (phi_diff hSR hfR hfR' ⟨hr0, hr.2.le⟩).trans ?_
      have h3 : scaleNorm (Ioo r S) 2 (parNormDiff A A' 0 2 2 φ φ') ≤ d :=
        (scaleNorm_mono_set (Ioo_subset_Ioo_left hr0.le) _ _).trans (hdist 1 (by simp))
      refine (add_le_add hdφ (mul_le_mul' le_rfl h3)).trans ?_
      have h4 : 1 + ENNReal.ofReal (Real.log (S / r) ^ (1 / 2 : ℝ)) ≤ 4 * lowWt r := by
        have hl : 0 ≤ Real.log (S / r) ^ (1 / 2 : ℝ) :=
          Real.rpow_nonneg (Real.log_nonneg ((one_le_div hr0).2 hr.2.le)) _
        rw [lowWt, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hl,
          ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (low_log_le hr0 hr.2.le hS1.le)
      refine le_trans (le_of_eq ?_) (mul_le_mul' h4 le_rfl)
      rw [add_mul, one_mul]
    have hG : ∀ l, eLpNorm (fun x : Plane => covD A (ex l) φ (r, x) - covD A' (ex l) φ' (r, x))
        2 volume ≤ lowWt r ^ 8 * g r := by
      intro l
      refine le_lowWt_pow_mul hr0 8 ?_
      have e : ((8 : ℕ) : ℝ) / 16 = 0 + ((1 : ℕ) : ℝ) / 2 := by norm_num
      have eg : g r = ENNReal.ofReal (r ^ (0 + ((1 : ℕ) : ℝ) / 2)) *
          jetDiff A A' 1 2 φ φ' r := rfl
      rw [e, eg, jetDiff_one]
      exact mul_le_mul' le_rfl (Finset.single_le_sum (f := fun j => eLpNorm (fun x : Plane =>
        covD A (ex j) φ (r, x) - covD A' (ex j) φ' (r, x)) 2 volume) (fun _ _ => zero_le)
        (Finset.mem_univ l))
    have := eLpNorm_lowSource_sub_le hrR hr1 hAs hAs' hφs hφs' ENNReal.coe_ne_top
      (hB r hrR) (hB' r hrR) hFd hN hG j
    refine this.trans_eq ?_
    rw [hL]
    push_cast
    ring
  -- the Duhamel integrals
  set F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
    ∑ j, eLpNorm (fun x : Plane => duhamel (fun w => (lowSource A φ j w : ℂ)) (s, x) -
      duhamel (fun w => (lowSource A' φ' j w : ℂ)) (s, x)) 2 volume with hFdef
  have hcont : ∀ j, ContinuousOn (fun w => (lowSource A φ j w : ℂ)) (slab R) := fun j =>
    continuousOn_lowSource hAs hφs j
  have hcont' : ∀ j, ContinuousOn (fun w => (lowSource A' φ' j w : ℂ)) (slab R) := fun j =>
    continuousOn_lowSource hAs' hφs' j
  have hFs : ∀ s ∈ Ioc 0 S, F s ≤ (P : ℝ≥0∞) * ENNReal.ofReal (s ^ (7 / 16 : ℝ)) * d := by
    intro s hs
    have hsR : s ∈ Ioo 0 R := ⟨hs.1, hs.2.trans_lt hSR⟩
    have hj : ∀ j, eLpNorm (fun x : Plane => duhamel (fun w => (lowSource A φ j w : ℂ)) (s, x) -
        duhamel (fun w => (lowSource A' φ' j w : ℂ)) (s, x)) 2 volume ≤
          (Cdu : ℝ≥0∞) * ((L : ℝ≥0∞) * (20 * ENNReal.ofReal (s ^ (-(1 / 16) : ℝ)) * d)) := by
      intro j
      have esub : (fun x : Plane => duhamel (fun w => (lowSource A φ j w : ℂ)) (s, x) -
          duhamel (fun w => (lowSource A' φ' j w : ℂ)) (s, x)) = fun x =>
            duhamel (fun w => (lowSource A φ j w : ℂ) - (lowSource A' φ' j w : ℂ)) (s, x) := by
        funext x
        exact (duhamel_sub_of_integrable (hcont j) (hcont' j)
          (lintegral_eLpNorm_lowSource_lt_top hAs hφs hB hR0 j)
          (lintegral_eLpNorm_lowSource_lt_top hAs' hφs' hB' hR0 j)
          (show ((s, x) : HPlane) ∈ slab R from mem_slab.2 hsR)).symm
      rw [esub]
      have h43 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
        rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num
      have h432 : (4 / 3 : ℝ≥0∞) ≤ 2 := by
        rw [ENNReal.div_le_iff_le_mul (by simp) (by simp)]; norm_num
      refine (hdu (4 / 3) R s _ h43 h432 ((hcont j).sub (hcont' j))
        ⟨hs.1, hsR.2.le⟩).trans (mul_le_mul' le_rfl ?_)
      have eexp : -((((4 : ℝ≥0∞) / 3)⁻¹).toReal - 1 / 2) = -(1 / 4) := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_div]
        norm_num
      rw [eexp]
      refine le_trans (setLIntegral_mono' (g := fun r => (L : ℝ≥0∞) *
        (ENNReal.ofReal ((s - r) ^ (-(1 / 4) : ℝ)) * (lowWt r ^ 13 * (d + g r))))
        measurableSet_Ioo fun r hr => ?_) ?_
      · refine (mul_le_mul' le_rfl (hsrc j r ⟨hr.1, hr.2.trans_le hs.2⟩)).trans_eq ?_
        rw [mul_left_comm]
      · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        exact mul_le_mul' le_rfl (lintegral_low_le hs.1 hs.2 hgm hgd)
    have hpow : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ENNReal.ofReal (s ^ (-(1 / 16) : ℝ)) =
        ENNReal.ofReal (s ^ (7 / 16 : ℝ)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1]
      norm_num
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => hj j)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_nsmul, ← hpow, hP]
    push_cast
    ring
  have hsup : supNorm (Ioc 0 S) F ≤ (P : ℝ≥0∞) * d := by
    refine iSup₂_le fun s hs => (hFs s hs).trans ?_
    have : ENNReal.ofReal (s ^ (7 / 16 : ℝ)) ≤ 1 :=
      ENNReal.ofReal_le_one.2 (Real.rpow_le_one hs.1.le (hs.2.trans hS1.le) (by norm_num))
    exact mul_le_mul' ((mul_le_mul' le_rfl this).trans_eq (mul_one _)) le_rfl
  have hscale : scaleNorm (Ioo 0 S) 2 F ≤ 2 * ((P : ℝ≥0∞) * d) := by
    have hFm : AEMeasurable F (volume.restrict (Ioo 0 S)) := by
      refine AEMeasurable.mul (by fun_prop) (Finset.aemeasurable_fun_sum _ fun j _ => ?_)
      exact (aemeasurable_eLpNorm_duhamel_sub (hcont j) (hcont' j)).mono_set
        (Ioo_subset_Ioo_right hSR.le)
    set c : ℝ≥0 := ((P : ℝ≥0∞) * d).toNNReal with hc
    have hcd : (c : ℝ≥0∞) = (P : ℝ≥0∞) * d :=
      ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hdtop)
    set w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (7 / 16 : ℝ)) with hw
    have hwm : AEMeasurable w (volume.restrict (Ioo 0 S)) := by fun_prop
    have hFw : scaleNorm (Ioo 0 S) 2 F ≤ scaleNorm (Ioo 0 S) 2 (fun s => c * w s) := by
      refine scaleNorm_mono measurableSet_Ioo hFm fun s hs => ?_
      refine (hFs s (Ioo_subset_Ioc_self hs)).trans_eq ?_
      rw [hcd, mul_right_comm]
    have hwn : scaleNorm (Ioo 0 S) 2 w ≤ 2 := by
      have hsq : ∫⁻ r, w r ^ (2 : ℝ) ∂heatMeasure (Ioo 0 S) ≤ 4 := by
        rw [lintegral_heatMeasure (g := fun r => w r ^ (2 : ℝ)) (hwm.pow_const _)]
        have e : ∀ r ∈ Ioo 0 S, w r ^ (2 : ℝ) * ENNReal.ofReal r⁻¹ =
            ENNReal.ofReal (r ^ (-(1 / 8) : ℝ)) := by
          intro r hr
          rw [hw, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr.1.le _) zero_le_two,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hr.1.le _) _),
            ← Real.rpow_mul hr.1.le, ← Real.rpow_neg_one r, ← Real.rpow_add hr.1]
          norm_num
        rw [setLIntegral_congr_fun measurableSet_Ioo e]
        have hint : IntegrableOn (fun r : ℝ => r ^ (-(1 / 8) : ℝ)) (Ioo 0 1) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
        refine (lintegral_mono_set (Ioo_subset_Ioo_right hS1.le)).trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => Real.rpow_nonneg hr.1.le _),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by norm_num)), ← ENNReal.ofReal_ofNat 4]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.one_rpow, Real.zero_rpow (by norm_num)]
        norm_num
      rw [scaleNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (hwm.mono_ac (heatMeasure_absolutelyContinuous _)).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, eNorm_eq_self]
      refine (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq ?_
      rw [show (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
      norm_num
    refine hFw.trans ((scaleNorm_const_mul_le c hwm).trans ?_)
    rw [hcd, mul_comm (2 : ℝ≥0∞)]
    exact mul_le_mul' le_rfl hwn
  refine (add_le_add hsup hscale).trans ?_
  have e : (P : ℝ≥0∞) * d + 2 * ((P : ℝ≥0∞) * d) = ((3 * P : ℝ≥0) : ℝ≥0∞) * d := by
    push_cast
    ring
  rw [e]
  exact mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl

end Magnetic
