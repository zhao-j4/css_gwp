module

public import css_gwp.Caloric.MagneticDiff.Energy
public import css_gwp.Caloric.GaussDiff
import css_gwp.Caloric.MagneticDiff.Products
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.GaussTension
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Heat.Initial
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Complex.ExponentialBounds
import css_gwp.Magnetic.Parabolic.DiffSource

/-!
# The magnetic field difference bounds

`eq:F12-diff` and `eq:F12-diff-lot`. The difference `δF₁₂` of the magnetic fields of two caloric
solutions solves the heat equation; the energy identity reduces the bound to the dissipation
`‖(s^{1/2}∇)δF₁₂‖_{L²_{ds/s} L²}`, which is split into the Gauss tension field and the products
`φ̄ 𝐃φ`, at high and low frequencies.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

/-! ### Integrals in heat-time -/

public section

/-- `1 + log^{1/2}(S/r) ≤ (3 + log^{1/2}(S/s₀)) (s₀/r)^{1/4}` for `r ≤ s₀ ≤ S`. -/
lemma one_add_sqrt_log_le {S s₀ r : ℝ} (hr : 0 < r) (hrs : r ≤ s₀) (hs : s₀ ≤ S) :
    r ^ (1 / 2 : ℝ) * (1 + Real.log (S / r) ^ (1 / 2 : ℝ)) ≤
      (3 + Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (s₀ ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ)) := by
  have hs0 : 0 < s₀ := hr.trans_le hrs
  have hS : 0 < S := hs0.trans_le hs
  set t := s₀ / r with ht
  have ht1 : 1 ≤ t := (one_le_div hr).2 hrs
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  set q := t ^ (1 / 4 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow ht1 (by norm_num)
  have ha : 0 ≤ Real.log (S / s₀) := Real.log_nonneg ((one_le_div hs0).2 hs)
  have hb : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hsum : Real.log (S / r) = Real.log (S / s₀) + Real.log t := by
    rw [ht, Real.log_div hS.ne' hr.ne', Real.log_div hS.ne' hs0.ne',
      Real.log_div hs0.ne' hr.ne']
    ring
  have hlt : Real.log t ≤ 4 * q ^ 2 := by
    have h1 := Real.log_le_rpow_div ht0 (ε := 1 / 2) (by norm_num)
    have h2 : q ^ 2 = t ^ (1 / 2 : ℝ) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul ht0]
      norm_num
    rw [h2]
    have := Real.rpow_nonneg ht0 (1 / 2 : ℝ)
    linarith only [h1, this]
  have hsq : Real.log (S / r) ^ (1 / 2 : ℝ) ≤ Real.log (S / s₀) ^ (1 / 2 : ℝ) + 2 * q := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsum, Real.sqrt_le_left (by positivity)]
    have h1 := Real.sq_sqrt ha
    have h2 := mul_nonneg (Real.sqrt_nonneg (Real.log (S / s₀))) (zero_le_one.trans hq1)
    nlinarith only [h1, h2, hlt]
  have hmain : 1 + Real.log (S / r) ^ (1 / 2 : ℝ) ≤
      (3 + Real.log (S / s₀) ^ (1 / 2 : ℝ)) * q := by
    have hA : 0 ≤ Real.log (S / s₀) ^ (1 / 2 : ℝ) := Real.rpow_nonneg ha _
    have := mul_le_mul_of_nonneg_left hq1 hA
    nlinarith only [hsq, hq1, this]
  have hw : r ^ (1 / 2 : ℝ) * q = s₀ ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ) := by
    rw [hq, ht, Real.div_rpow hs0.le hr.le]
    have h1 : r ^ (1 / 2 : ℝ) = r ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hr]; norm_num
    have h2 : r ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    rw [h1]
    field_simp
  refine (mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg hr.le _)).trans_eq ?_
  rw [← hw]
  ring

end

/-- `‖b‖_{L²_{ds/s}(0, s₀)}` for `b = (s₀ r)^{1/4}`. -/
private lemma scaleNorm_quarter_le {s₀ : ℝ} (hs₀ : 0 < s₀) :
    scaleNorm (Ioo 0 s₀) 2 (fun r => ENNReal.ofReal (s₀ ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ))) ≤
      2 * ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) := by
  have hm : Measurable fun r : ℝ => ENNReal.ofReal (s₀ ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ)) := by
    fun_prop
  rw [scaleNorm_two_eq hm.aemeasurable]
  have hle : ∫⁻ r in Ioo 0 s₀, ENNReal.ofReal (s₀ ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ)) ^ 2 *
      ENNReal.ofReal r⁻¹ ≤ (2 * ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ))) ^ 2 := by
    have hpt : ∀ r ∈ Ioo 0 s₀, ENNReal.ofReal (s₀ ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ)) ^ 2 *
        ENNReal.ofReal r⁻¹ =
          ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have h4 : ∀ x : ℝ, 0 < x → (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := fun x hx => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
      have h5 : r ^ (1 / 2 : ℝ) * r⁻¹ = r ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hr0]; norm_num
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), mul_pow, h4 _ hs₀, h4 _ hr0, mul_assoc, h5]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioo_rpow_neg hs₀.le (by norm_num : (1 / 2 : ℝ) < 1),
      ← ENNReal.ofReal_mul (by positivity), mul_pow, ← ENNReal.ofReal_pow (by positivity),
      show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by
        rw [ENNReal.ofReal_ofNat]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1]
    have := sq_nonneg (s₀ ^ (1 / 2 : ℝ))
    nlinarith only [this]
  refine (ENNReal.rpow_le_rpow hle (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `‖r^{1/2}‖_{L²_{ds/s}(0, S)} ≤ 1` for `S ≤ 1`. -/
private lemma scaleNorm_sqrt_le {S : ℝ} (hS1 : S ≤ 1) :
    scaleNorm (Ioo 0 S) 2 (fun r => ENNReal.ofReal (r ^ (1 / 2 : ℝ))) ≤ 1 := by
  have hm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ (1 / 2 : ℝ)) := by fun_prop
  rw [scaleNorm_two_eq hm.aemeasurable]
  refine ENNReal.rpow_le_one ?_ (by norm_num)
  refine le_trans (setLIntegral_mono' (g := fun _ => 1) measurableSet_Ioo fun r hr => ?_) ?_
  · rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hr.1.le _),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg hr.1.le _) _),
      ← Real.sqrt_eq_rpow, Real.sq_sqrt hr.1.le, mul_inv_cancel₀ hr.1.ne', ENNReal.ofReal_one]
  · rw [setLIntegral_one, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_le_one.2 hS1

/-- Splitting a heat-time interval. -/
private lemma scaleNorm_two_split {I J K : Set ℝ} (h : I ⊆ J ∪ K) {g : ℝ → ℝ≥0∞}
    (hJ : AEMeasurable g (volume.restrict J)) (hK : AEMeasurable g (volume.restrict K)) :
    scaleNorm I 2 g ≤ scaleNorm J 2 g + scaleNorm K 2 g := by
  have hI : AEMeasurable g (volume.restrict I) :=
    (aemeasurable_union_iff.2 ⟨hJ, hK⟩).mono_measure (Measure.restrict_mono h le_rfl)
  rw [scaleNorm_two_eq hI, scaleNorm_two_eq hJ, scaleNorm_two_eq hK]
  refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
    (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))
  exact (lintegral_mono_set h).trans (lintegral_union_le _ _ _)

/-! ### The estimates for the gradient of `δF₁₂` -/

public section

/-- The three bounds for `‖(s^{1/2}∇)δF₁₂(s)‖₂`: a pointwise bound, the low-frequency part in
`L²_{ds/s}`, and the whole norm. -/
theorem magDiffGrad_bounds {lam S : ℝ} (hlam : 0 < lam) (N M : ℕ) : ∃ c : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' →
    (∀ r ∈ Ioo 0 S, magDiffGrad A A' r ≤
      c * ENNReal.ofReal (r ^ (1 / 2 : ℝ) * (1 + Real.log (S / r) ^ (1 / 2 : ℝ)))) ∧
    (∀ s₀ ∈ Ioo 0 S, scaleNorm (Ico s₀ S) 2 (magDiffGrad A A') ≤
      c * ENNReal.ofReal (1 + Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        distE0 N M S X X' A A' φ φ') ∧
    (∀ s₀, 0 < s₀ → s₀ < S / 1000 → scaleNorm (Ioo 0 S) 2 (magDiffGrad A A') ≤
      c * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ')) := by
  obtain ⟨κ, μ, ν, hcb⟩ := config_bounds hlam S
  obtain ⟨Cg, hg⟩ := gauss_diff
  set D : ℝ≥0 := (2 * S ^ (-(1 / 2) : ℝ)).toNNReal with hD
  set cg : ℝ≥0 := Cg * (1 + (D + D)) with hcg
  set c1 : ℝ≥0 := 2 * κ * μ with hc1
  set c2 : ℝ≥0 := ν + μ + κ with hc2
  refine ⟨(c1 + 2 * μ) + (cg + c2) + (8 * c1 + cg + 2 * c2), fun X X' A A' φ φ' h h' => ?_⟩
  obtain ⟨T, hST, hf, hf'⟩ := h.common_flow h'
  obtain ⟨hS, hS1, -, hDφ, -⟩ := h.basic hlam
  obtain ⟨-, -, -, hDφ', -⟩ := h'.basic hlam
  obtain ⟨p1, p2, p3, p4, p5⟩ := hcb X A φ h
  obtain ⟨q1, q2, -, -, q5⟩ := hcb X' A' φ' h'
  set d := distE0 N M S X X' A A' φ φ' with hd
  obtain ⟨-, hdS, hdG, hd1, hd2⟩ := le_distE0_parts N M S X X' A A' φ φ'
  rw [← hd] at hdS hdG hd1 hd2
  have hsub : ∀ r ∈ Ioo 0 S, r ∈ Ioo 0 T := fun r hr => ⟨hr.1, hr.2.trans hST⟩
  have hIoo : Ioo 0 S ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hST.le
  have hW : ContDiffOn ℝ ∞ (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) (slab T) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_magField (isOpen_slab T) hf.ym.smooth).sub
        (contDiffOn_magField (isOpen_slab T) hf'.ym.smooth))
  have hfm : AEMeasurable (magDiffGrad A A') (volume.restrict (Ioo 0 S)) :=
    (aemeasurable_parNorm (A := 0) contDiffOn_const hW 0 1 2).mono_measure
      (Measure.restrict_mono hIoo le_rfl)
  set g := parNorm 0 0 1 2 (fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ)) with hgdef
  have hGs : ContDiffOn ℝ ∞ (fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ))
      (slab T) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_gaussField hf).sub (contDiffOn_gaussField hf'))
  have hgm : AEMeasurable g (volume.restrict (Ioo 0 S)) :=
    (aemeasurable_parNorm (A := 0) contDiffOn_const hGs 0 1 2).mono_measure
      (Measure.restrict_mono hIoo le_rfl)
  have hgn : scaleNorm (Ioo 0 S) 2 g ≤ cg * d := by
    refine le_trans (le_add_self.trans (hg lam S X X' A A' φ φ' hlam h h')) ?_
    have h1 : ∑ j, eLpNorm (X.Dφ j) 2 volume + ∑ j, eLpNorm (X'.Dφ j) 2 volume ≤
        ((D + D : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add]
      exact add_le_add hDφ hDφ'
    refine (mul_le_mul' le_rfl (add_le_add hdG (mul_le_mul' h1 hd1))).trans_eq ?_
    rw [hcg]
    push_cast
    ring
  -- measurability of the comparison functions
  have hpm : AEMeasurable (parNorm A 0 1 ⊤ φ) (volume.restrict (Ioo 0 S)) :=
    (aemeasurable_parNorm hf.ym.smooth hf.smooth 0 1 ⊤).mono_measure
      (Measure.restrict_mono hIoo le_rfl)
  have hdm : AEMeasurable (parNormDiff A A' 0 1 2 φ φ') (volume.restrict (Ioo 0 S)) :=
    (aemeasurable_parNormDiff hf.ym.smooth hf'.ym.smooth hf.smooth hf'.smooth 0 1 2).mono_measure
      (Measure.restrict_mono hIoo le_rfl)
  set w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (1 / 2 : ℝ)) with hw
  have hwm : Measurable w := by fun_prop
  set a : ℝ → ℝ≥0∞ := fun r => parNorm A 0 1 ⊤ φ r + (μ : ℝ≥0∞) * w r with ha
  have ham : AEMeasurable a (volume.restrict (Ioo 0 S)) :=
    hpm.add (hwm.const_mul _).aemeasurable
  have han : scaleNorm (Ioo 0 S) 2 a ≤ ν + μ := by
    refine (scaleNorm_add_le one_le_two _ _).trans (add_le_add p4 ?_)
    refine (scaleNorm_const_mul_le_of_ne_top ENNReal.coe_ne_top hwm.aemeasurable).trans ?_
    exact (mul_le_mul' le_rfl (scaleNorm_sqrt_le hS1.le)).trans_eq (mul_one _)
  -- the low frequencies
  have hlow : ∀ s₀ ∈ Ioo 0 S, ∀ r ∈ Ico s₀ S, prodDiff A A' φ φ' r ≤
      ENNReal.ofReal (1 + Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (d * a r + κ * parNormDiff A A' 0 1 2 φ φ' r) := by
    intro s₀ hs₀ r hr
    have hr' : r ∈ Ioo 0 S := ⟨hs₀.1.trans_le hr.1, hr.2⟩
    have := prodDiff_le_low hf hf' hST hr' hs₀.1 hr.1 (q1 r hr') (p2 r hr') (p3 r hr') hdS hd2
    simpa only [ha, hw, mul_comm (μ : ℝ≥0∞)] using this
  have hb2 : ∀ s₀ ∈ Ioo 0 S, ∀ I : Set ℝ, I ⊆ Ioo 0 S →
      scaleNorm I 2 (fun r => ENNReal.ofReal (1 + Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (d * a r + κ * parNormDiff A A' 0 1 2 φ φ' r)) ≤
      ENNReal.ofReal (1 + Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (c2 * d) := by
    intro s₀ hs₀ I hI
    refine (scaleNorm_mono_set hI _ _).trans ?_
    by_cases hdt : d = ⊤
    · have hc0 : (c2 : ℝ≥0∞) * d = 0 ∨ (c2 : ℝ≥0∞) * d = ⊤ := by
        rcases eq_or_ne c2 0 with h0 | h0
        · exact Or.inl (by simp [h0])
        · exact Or.inr (by rw [hdt, ENNReal.mul_top (by simpa using h0)])
      rcases hc0 with h0 | h0
      · have hc : c2 = 0 := by
          rcases mul_eq_zero.1 h0 with h1 | h1
          · exact_mod_cast h1
          · rw [hdt] at h1; exact absurd h1 ENNReal.top_ne_zero
        have hν : ν = 0 ∧ μ = 0 ∧ κ = 0 := by
          rw [hc2, add_eq_zero, add_eq_zero] at hc
          exact ⟨hc.1.1, hc.1.2, hc.2⟩
        have ha0 : scaleNorm (Ioo 0 S) 2 a = 0 := by
          refine nonpos_iff_eq_zero.1 (han.trans_eq ?_)
          simp [hν.1, hν.2.1]
        have hae : ∀ᵐ r ∂volume.restrict (Ioo 0 S), a r = 0 := by
          rw [scaleNorm_two_eq ham, ENNReal.rpow_eq_zero_iff_of_pos (by norm_num),
            lintegral_eq_zero_iff' (f := fun r => a r ^ 2 * ENNReal.ofReal r⁻¹)
              ((ham.pow_const 2).mul (show Measurable fun r : ℝ => ENNReal.ofReal r⁻¹ by
                fun_prop).aemeasurable)] at ha0
          filter_upwards [ha0, ae_restrict_mem measurableSet_Ioo] with r hr1 hr2
          rcases mul_eq_zero.1 hr1 with h1 | h1
          · exact (pow_eq_zero_iff two_ne_zero).1 h1
          · exact absurd (ENNReal.ofReal_eq_zero.1 h1) (not_le.2 (inv_pos.2 hr2.1))
        refine le_trans (le_of_eq ?_) zero_le
        unfold scaleNorm
        refine (eLpNorm_congr_ae ((heatMeasure_absolutelyContinuous _) ?_)).trans
          (eLpNorm_zero (ε := ℝ≥0∞))
        filter_upwards [hae] with r hr1
        simp [hr1, hν.2.2]
      · rw [h0, ENNReal.mul_top]
        · exact le_top
        · exact (ENNReal.ofReal_pos.2 (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg
            (Real.log_nonneg ((one_le_div hs₀.1).2 hs₀.2.le)) _))).ne'
    have hm1 : AEMeasurable (fun r => d * a r) (volume.restrict (Ioo 0 S)) := ham.const_mul d
    have hm2 : AEMeasurable (fun r => (κ : ℝ≥0∞) * parNormDiff A A' 0 1 2 φ φ' r)
        (volume.restrict (Ioo 0 S)) := hdm.const_mul _
    refine (scaleNorm_const_mul_le_of_ne_top (by exact ENNReal.ofReal_ne_top)
      (hm1.add hm2)).trans (mul_le_mul' le_rfl ?_)
    refine (scaleNorm_add_le one_le_two _ _).trans ?_
    refine (add_le_add ((scaleNorm_const_mul_le_of_ne_top hdt ham).trans (mul_le_mul' le_rfl han))
      ((scaleNorm_const_mul_le_of_ne_top ENNReal.coe_ne_top hdm).trans
        (mul_le_mul' le_rfl hd1))).trans_eq ?_
    rw [hc2]
    push_cast
    ring
  have hsplit : ∀ r ∈ Ioo 0 S, magDiffGrad A A' r ≤ g r + prodDiff A A' φ φ' r := fun r hr =>
    (magDiffGrad_le hf hf' (hsub r hr)).trans_eq (add_comm _ _)
  have hpt : ∀ r ∈ Ioo 0 S, prodDiff A A' φ φ' r ≤
      c1 * ENNReal.ofReal (r ^ (1 / 2 : ℝ) * (1 + Real.log (S / r) ^ (1 / 2 : ℝ))) :=
    fun r hr => prodDiff_le_high hf hf' hST hr (p1 r hr) (q1 r hr) (p2 r hr) (q2 r hr)
  -- the three claims
  set c : ℝ≥0 := (c1 + 2 * μ) + (cg + c2) + (8 * c1 + cg + 2 * c2) with hc
  have k1 : c1 + 2 * μ ≤ c := by rw [hc]; exact le_add_right le_self_add
  have k2 : cg + c2 ≤ c := by rw [hc]; exact le_add_right le_add_self
  have k3 : 8 * c1 + cg + 2 * c2 ≤ c := by rw [hc]; exact le_add_self
  refine ⟨fun r hr => ?_, fun s₀ hs₀ => ?_, fun s₀ hs₀ hsS => ?_⟩
  · have hlog : 0 ≤ Real.log (S / r) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (Real.log_nonneg ((one_le_div hr.1).2 hr.2.le)) _
    set b := ENNReal.ofReal (r ^ (1 / 2 : ℝ) * (1 + Real.log (S / r) ^ (1 / 2 : ℝ))) with hb
    have hwb : w r ≤ b := ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right
      (Real.rpow_nonneg hr.1.le _) (le_add_of_nonneg_right hlog))
    have hg2 : g r ≤ (2 * μ : ℝ≥0) * b := by
      have h1 : g r ≤ parNorm 0 0 1 2 (fun z => (gaussField A φ z : ℂ)) r +
          parNorm 0 0 1 2 (fun z => (gaussField A' φ' z : ℂ)) r := by
        rw [hgdef, parNorm_one, parNorm_gauss hf (hsub r hr), parNorm_gauss hf' (hsub r hr),
          zero_add, ← mul_add, ← Finset.sum_add_distrib]
        gcongr with j
        have hΩ := isOpen_slab T
        have c1G := continuous_slice_of_continuousOn_slab
          (contDiffOn_fderiv_apply hΩ (contDiffOn_gaussField hf) (ex j)).continuousOn (hsub r hr)
        have c2G := continuous_slice_of_continuousOn_slab
          (contDiffOn_fderiv_apply hΩ (contDiffOn_gaussField hf') (ex j)).continuousOn (hsub r hr)
        have he : (fun x : Plane => covD 0 (ex j)
            (fun z => ((gaussField A φ z - gaussField A' φ' z : ℝ) : ℂ)) (r, x)) =
            (fun x : Plane => ((fderiv ℝ (gaussField A φ) (r, x) (ex j) : ℝ) : ℂ)) -
              fun x => ((fderiv ℝ (gaussField A' φ') (r, x) (ex j) : ℝ) : ℂ) := by
          funext x
          have hz : ((r, x) : HPlane) ∈ slab T := mem_slab.2 (hsub r hr)
          have h1 := ((contDiffOn_gaussField hf).contDiffAt (hΩ.mem_nhds hz)).differentiableAt
            (by simp)
          have h2 := ((contDiffOn_gaussField hf').contDiffAt (hΩ.mem_nhds hz)).differentiableAt
            (by simp)
          rw [show ∀ f : HPlane → ℂ, covD 0 (ex j) f (r, x) = fderiv ℝ f (r, x) (ex j) from
            fun f => by simp [covD], fderiv_ofReal (h1.fun_sub h2), fderiv_fun_sub h1 h2]
          simp
        rw [he]
        refine (eLpNorm_sub_le one_le_two).trans_eq ?_
        rw [eLpNorm_ofReal_comp c1G.aestronglyMeasurable,
          eLpNorm_ofReal_comp c2G.aestronglyMeasurable]
      refine h1.trans ((add_le_add ((p5 r hr).trans (mul_le_mul' hwb le_rfl))
        ((q5 r hr).trans (mul_le_mul' hwb le_rfl))).trans_eq ?_)
      push_cast
      ring
    refine (hsplit r hr).trans ((add_le_add hg2 (hpt r hr)).trans ?_)
    rw [← add_mul, ← ENNReal.coe_add, add_comm (2 * μ)]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 k1) le_rfl
  · set L := ENNReal.ofReal (1 + Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
    have hI : Ico s₀ S ⊆ Ioo 0 S := fun r hr => ⟨hs₀.1.trans_le hr.1, hr.2⟩
    have hL1 : 1 ≤ L := by
      rw [hL, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
        (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hs₀.1).2 hs₀.2.le)) _))
    have h1 : scaleNorm (Ico s₀ S) 2 (magDiffGrad A A') ≤ scaleNorm (Ico s₀ S) 2 (fun r =>
        g r + L * (d * a r + κ * parNormDiff A A' 0 1 2 φ φ' r)) :=
      scaleNorm_mono_ae (hfm.mono_measure (Measure.restrict_mono hI le_rfl))
        (ae_restrict_of_forall_mem measurableSet_Ico fun r hr =>
          (hsplit r (hI hr)).trans (add_le_add le_rfl (hlow s₀ hs₀ r hr)))
    refine h1.trans ((scaleNorm_add_le one_le_two _ _).trans ?_)
    refine (add_le_add (((scaleNorm_mono_set hI _ _).trans hgn).trans
      (le_mul_of_one_le_left' hL1)) (hb2 s₀ hs₀ _ hI)).trans ?_
    rw [← mul_add, ← add_mul, ← ENNReal.coe_add, mul_left_comm, mul_assoc]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 k2) le_rfl
  · have hs₀S : s₀ < S := hsS.trans (by linarith only [hS])
    have hs₀' : s₀ ∈ Ioo 0 S := ⟨hs₀, hs₀S⟩
    set ℓ := Real.log (S / s₀) ^ (1 / 2 : ℝ) with hℓ
    have hℓ1 : 1 ≤ ℓ := by
      refine Real.one_le_rpow ?_ (by norm_num)
      rw [Real.le_log_iff_exp_le (div_pos hS hs₀)]
      have h1 : (1000 : ℝ) ≤ S / s₀ := by
        rw [le_div_iff₀ hs₀]
        rw [lt_div_iff₀ (by norm_num)] at hsS
        linarith only [hsS]
      have h2 := Real.exp_one_lt_three
      linarith only [h1, h2]
    have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ1
    set L := ENNReal.ofReal ℓ with hL
    have hL1 : 1 ≤ L := by
      rw [hL, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hℓ1
    have hL2 : ENNReal.ofReal (1 + ℓ) ≤ 2 * L := by
      rw [hL, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hℓ1])
    have hL3 : ENNReal.ofReal (3 + ℓ) ≤ 4 * L := by
      rw [hL, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hℓ1])
    set q : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (s₀ ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ)) with hq
    have hqm : Measurable q := by fun_prop
    set b1 : ℝ → ℝ≥0∞ := fun r => c1 * ENNReal.ofReal (3 + ℓ) * q r with hb1
    have hb1m : Measurable b1 := hqm.const_mul _
    set b2 : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (1 + ℓ) *
      (d * a r + κ * parNormDiff A A' 0 1 2 φ φ' r) with hb2def
    have hb2m : AEMeasurable b2 (volume.restrict (Ioo 0 S)) :=
      ((ham.const_mul d).add (hdm.const_mul _)).const_mul _
    set bb : ℝ → ℝ≥0∞ := fun r => if r < s₀ then b1 r else b2 r with hbb
    have hb1eq : bb =ᵐ[volume.restrict (Ioo 0 s₀)] b1 :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ite_eq_left hr.2
    have hb2eq : bb =ᵐ[volume.restrict (Ico s₀ S)] b2 :=
      ae_restrict_of_forall_mem measurableSet_Ico fun r hr => ite_eq_right (not_lt.2 hr.1)
    have hI : Ico s₀ S ⊆ Ioo 0 S := fun r hr => ⟨hs₀.trans_le hr.1, hr.2⟩
    have hbbJ : AEMeasurable bb (volume.restrict (Ioo 0 s₀)) := hb1m.aemeasurable.congr hb1eq.symm
    have hbbK : AEMeasurable bb (volume.restrict (Ico s₀ S)) :=
      (hb2m.mono_measure (Measure.restrict_mono hI le_rfl)).congr hb2eq.symm
    have hcover : Ioo 0 S ⊆ Ioo 0 s₀ ∪ Ico s₀ S := fun r hr => by
      rcases lt_or_ge r s₀ with h1 | h1
      · exact Or.inl ⟨hr.1, h1⟩
      · exact Or.inr ⟨h1, hr.2⟩
    have hbbn : scaleNorm (Ioo 0 S) 2 bb ≤
        c1 * (4 * L) * (2 * ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ))) +
          2 * L * (c2 * d) := by
      refine (scaleNorm_two_split hcover hbbJ hbbK).trans (add_le_add ?_ ?_)
      · have he : scaleNorm (Ioo 0 s₀) 2 bb = scaleNorm (Ioo 0 s₀) 2 b1 :=
          eLpNorm_congr_ae ((heatMeasure_absolutelyContinuous _) hb1eq)
        rw [he]
        refine (scaleNorm_const_mul_le_of_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
          ENNReal.ofReal_ne_top) hqm.aemeasurable).trans ?_
        exact mul_le_mul' (mul_le_mul' le_rfl hL3) (scaleNorm_quarter_le hs₀)
      · have he : scaleNorm (Ico s₀ S) 2 bb = scaleNorm (Ico s₀ S) 2 b2 :=
          eLpNorm_congr_ae ((heatMeasure_absolutelyContinuous _) hb2eq)
        rw [he]
        exact (hb2 s₀ hs₀' _ hI).trans (mul_le_mul' hL2 le_rfl)
    have h1 : scaleNorm (Ioo 0 S) 2 (magDiffGrad A A') ≤
        scaleNorm (Ioo 0 S) 2 (fun r => g r + bb r) := by
      refine scaleNorm_mono_ae hfm (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_)
      refine (hsplit r hr).trans (add_le_add le_rfl ?_)
      by_cases h2 : r < s₀
      · simp only [hbb, ite_eq_left h2, hb1, hq]
        refine (hpt r hr).trans ?_
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
          (one_add_sqrt_log_le hr.1 h2.le hs₀S.le))
      · simp only [hbb, ite_eq_right h2]
        exact hlow s₀ hs₀' r ⟨not_lt.1 h2, hr.2⟩
    set z := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hz
    refine h1.trans ((scaleNorm_add_le one_le_two _ _).trans ?_)
    refine (add_le_add (hgn.trans (le_mul_of_one_le_left' hL1)) hbbn).trans ?_
    have h3 : L * (cg * d) + (c1 * (4 * L) * (2 * z) + 2 * L * (c2 * d)) =
        L * (((8 * c1 : ℝ≥0) : ℝ≥0∞) * z + ((cg + 2 * c2 : ℝ≥0) : ℝ≥0∞) * d) := by
      push_cast
      ring
    rw [h3, mul_comm (c : ℝ≥0∞) L, mul_assoc L, mul_add (c : ℝ≥0∞)]
    refine mul_le_mul' le_rfl (add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' ?_ le_rfl))
    · exact ENNReal.coe_le_coe.2 (le_trans (le_add_right le_self_add) k3)
    · exact ENNReal.coe_le_coe.2 (le_trans (by rw [add_assoc]; exact le_add_self) k3)

end

/-! ### The magnetic field -/

/-- `‖δF(s)‖₂ ≤ 2 dist + 2 ‖(s^{1/2}∇)δF‖_{L²_{ds/s}(s, S)}` for `s ∈ (0, S]`. -/
private lemma slice_le {T S s : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') (hST : S < T) (hs : s ∈ Ioc 0 S)
    (M : ℕ) :
    eLpNorm (fun x : Plane => magField (fun z => A z - A' z) (s, x)) 2 volume ≤
      2 * distAS M S A A' + 2 * scaleNorm (Ioo s S) 2 (magDiffGrad A A') := by
  have hS : 0 < S := hs.1.trans_le hs.2
  obtain ⟨hB, hm, hF⟩ := diff_flow h h' (hS.trans hST)
  have hF₀ : MemLp (fun x => X.F x - X'.F x) 2 volume := X.memLp_F.sub X'.memLp_F
  have hcongr : scaleNorm (Ioo s S) 2 (parNorm 0 0 1 2
      (fun z => (magField (fun z => A z - A' z) z : ℂ))) =
      scaleNorm (Ioo s S) 2 (magDiffGrad A A') := by
    refine eLpNorm_congr_ae ((heatMeasure_absolutelyContinuous _)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_))
    refine parNorm_congr (T := T) (fun z hz => ?_) ⟨hs.1.trans hr.1, hr.2.trans hST⟩ _ _ _
    rw [hF hz]
  have h1 := magField_energy hB hm hF₀ hs.1 hs.2 hST
  rw [hcongr] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  have hd : ∀ (j k : Fin 2), eLpNorm (fun x : Plane =>
      fderiv ℝ (fun z => A z (ex k) - A' z (ex k)) (S, x) (ex j)) 2 volume ≤ distAS M S A A' := by
    intro j k
    have := eLpNorm_iterD_le_distAS (M := M) (m := 0) (by omega) S A A' k (fun _ => j)
    simpa only [List.ofFn_succ, List.ofFn_zero, iterD] using this
  have he : (fun x : Plane => magField (fun z => A z - A' z) (S, x)) =
      (fun x => fderiv ℝ (fun z => A z (ex 1) - A' z (ex 1)) (S, x) (ex 0)) -
        fun x => fderiv ℝ (fun z => A z (ex 0) - A' z (ex 0)) (S, x) (ex 1) := rfl
  rw [he, two_mul]
  exact (eLpNorm_sub_le one_le_two).trans (add_le_add (hd 0 1) (hd 1 0))

public section

/-- The data `δF̄` is bounded by the bounds for `δF(s)`, `s → 0`. -/
lemma data_le {T S : ℝ} {B : HConn} {F₀ : Plane → ℝ} (hB : IsYMHeatFlow T B)
    (hm : HasMagneticData T B F₀) (hF₀ : MemLp F₀ 2 volume) (hS : 0 < S) (hST : S < T)
    {c : ℝ≥0∞} (h : ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => magField B (s, x)) 2 volume ≤ c) :
    eLpNorm F₀ 2 volume ≤ c := by
  set f : Plane → ℂ := fun x => (F₀ x : ℂ) with hf
  have hfm : MemLp f 2 volume := hF₀.ofReal
  have hn : eLpNorm F₀ 2 volume = eLpNorm f 2 volume :=
    (eLpNorm_ofReal_comp hF₀.aestronglyMeasurable).symm
  have ht := (Heat.tendsto_eLpNorm_heat_sub hfm).const_add c
  rw [add_zero] at ht
  rw [hn]
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  have he : Magnetic.heat s f = fun x => (magField B (s, x) : ℂ) := by
    funext x
    rw [magField_eq_heat hB hm hF₀ ⟨hs.1, hs.2.trans hST⟩ x]
    simp only [heat, hf]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp
  have hc : Continuous fun x : Plane => magField B (s, x) :=
    continuous_slice_of_continuousOn_slab (contDiffOn_magField (isOpen_slab T) hB.smooth).continuousOn
      ⟨hs.1, hs.2.trans hST⟩
  have h1 : eLpNorm (Magnetic.heat s f) 2 volume ≤ c := by
    rw [he, eLpNorm_ofReal_comp hc.aestronglyMeasurable]
    exact h s hs
  have h2 : f = Magnetic.heat s f - (Magnetic.heat s f - f) := (sub_sub_cancel _ _).symm
  calc eLpNorm f 2 volume = eLpNorm (Magnetic.heat s f - (Magnetic.heat s f - f)) 2 volume :=
        congrArg (fun g => eLpNorm g 2 volume) h2
    _ ≤ eLpNorm (Magnetic.heat s f) 2 volume + eLpNorm (Magnetic.heat s f - f) 2 volume :=
        eLpNorm_sub_le one_le_two
    _ ≤ c + eLpNorm (Magnetic.heat s f - f) 2 volume := add_le_add h1 le_rfl

public section

end

/-- **Magnetic field difference bound, I** (paper: `eq:F12-diff`). -/
theorem magField_diff {lam S : ℝ} (hlam : 0 < lam) (n N M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (s₀ : ℝ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' → 0 < s₀ → s₀ < S / 1000 →
    supNorm (Ioc 0 S) (parNorm 0 0 n 2 (fun z => ((magField A z - magField A' z : ℝ) : ℂ))) +
        scaleNorm (Ioo 0 S) 2
          (parNorm 0 0 (n + 1) 2 (fun z => ((magField A z - magField A' z : ℝ) : ℂ))) ≤
      C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  obtain ⟨c, hc⟩ := magDiffGrad_bounds (S := S) hlam N M
  obtain ⟨C0, h0⟩ := magField_smoothing n
  obtain ⟨C1, h1⟩ := magField_strichartz (n + 1) (p := 2) le_rfl (by simp)
  refine ⟨(C0 + C1) * (2 + 2 * c), fun X X' A A' φ φ' s₀ h h' hs₀ hsS => ?_⟩
  obtain ⟨T, hST, hf, hf'⟩ := h.common_flow h'
  obtain ⟨hS, -⟩ := h.basic hlam
  have hT : 0 < T := hS.trans hST
  obtain ⟨hB, hm, hF⟩ := diff_flow hf hf' hT
  have hF₀ : MemLp (fun x => X.F x - X'.F x) 2 volume := X.memLp_F.sub X'.memLp_F
  set d := distE0 N M S X X' A A' φ φ' with hd
  set L := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  set z := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hz
  have hL1 : 1 ≤ L := by
    rw [hL, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_rpow ?_ (by norm_num))
    rw [Real.le_log_iff_exp_le (div_pos hS hs₀)]
    have h2 : (1000 : ℝ) ≤ S / s₀ := by
      rw [le_div_iff₀ hs₀]
      rw [lt_div_iff₀ (by norm_num)] at hsS
      linarith only [hsS]
    have h3 := Real.exp_one_lt_three
    linarith only [h2, h3]
  have hdAS : distAS M S A A' ≤ d := (le_distE0_parts N M S X X' A A' φ φ').1
  -- the bound for `δF(s)` in `L²`
  have hsup : ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x : Plane => magField (fun z => A z - A' z) (s, x)) 2 volume ≤
        (2 + 2 * c : ℝ≥0) * L * (z + d) := by
    intro s hs
    refine (slice_le hf hf' hST ⟨hs.1, hs.2.le⟩ M).trans ?_
    have h2 : distAS M S A A' ≤ L * (z + d) :=
      (hdAS.trans le_add_self).trans (le_mul_of_one_le_left' hL1)
    have h3 : scaleNorm (Ioo s S) 2 (magDiffGrad A A') ≤ c * L * (z + d) :=
      (scaleNorm_mono_set (Ioo_subset_Ioo hs.1.le le_rfl) _ _).trans
        ((hc X X' A A' φ φ' h h').2.2 s₀ hs₀ hsS)
    refine (add_le_add (mul_le_mul' le_rfl h2) (mul_le_mul' le_rfl h3)).trans_eq ?_
    push_cast
    ring
  have hdata := data_le hB hm hF₀ hS hST hsup
  have hpn : ∀ (k : ℕ), ∀ s ∈ Ioo 0 T,
      parNorm 0 0 k 2 (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) s =
        parNorm 0 (1 / 2 - ((2 : ℝ≥0∞)⁻¹).toReal) k 2
          (fun z => (magField (fun z => A z - A' z) z : ℂ)) s := by
    intro k s hs
    rw [show (1 / 2 : ℝ) - ((2 : ℝ≥0∞)⁻¹).toReal = 0 by simp]
    refine parNorm_congr (T := T) (fun y hy => ?_) hs _ _ _
    rw [hF hy]
  have hA : supNorm (Ioc 0 S) (parNorm 0 0 n 2
      (fun z => ((magField A z - magField A' z : ℝ) : ℂ))) ≤
        C0 * eLpNorm (fun x => X.F x - X'.F x) 2 volume := by
    refine supNorm_le fun s hs => ?_
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt hST⟩
    rw [hpn n s hsT]
    exact (le_supNorm (g := parNorm 0 (1 / 2 - ((2 : ℝ≥0∞)⁻¹).toReal) n 2
      (fun z => (magField (fun z => A z - A' z) z : ℂ))) hsT).trans (h0 2 T _ _ le_rfl hB hm)
  have hBB : scaleNorm (Ioo 0 S) 2 (parNorm 0 0 (n + 1) 2
      (fun z => ((magField A z - magField A' z : ℝ) : ℂ))) ≤
        C1 * eLpNorm (fun x => X.F x - X'.F x) 2 volume := by
    have he : scaleNorm (Ioo 0 S) 2 (parNorm 0 0 (n + 1) 2
        (fun z => ((magField A z - magField A' z : ℝ) : ℂ))) =
        scaleNorm (Ioo 0 S) 2 (parNorm 0 (1 / 2 - ((2 : ℝ≥0∞)⁻¹).toReal) (n + 1) 2
          (fun z => (magField (fun z => A z - A' z) z : ℂ))) :=
      eLpNorm_congr_ae ((heatMeasure_absolutelyContinuous _)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
          hpn (n + 1) s ⟨hs.1, hs.2.trans hST⟩))
    rw [he]
    exact (scaleNorm_mono_set (Ioo_subset_Ioo le_rfl hST.le) _ _).trans (h1 T _ _ hB hm)
  refine (add_le_add hA hBB).trans ?_
  rw [← add_mul, ← ENNReal.coe_add]
  refine (mul_le_mul' le_rfl hdata).trans_eq ?_
  push_cast
  ring

/-- **Magnetic field difference bound, II** (paper: `eq:F12-diff-lot`). -/
theorem magField_diff_weighted {lam S : ℝ} (hlam : 0 < lam) (N M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' →
    supNorm (Ioc 0 S) (fun s => ENNReal.ofReal (s ^ (1 / 8 : ℝ)) *
        eLpNorm (fun x : Plane => magField A (s, x) - magField A' (s, x)) 2 volume) ≤
      C * distE0 N M S X X' A A' φ φ' := by
  obtain ⟨c, hc⟩ := magDiffGrad_bounds (S := S) hlam N M
  refine ⟨2 + 20 * c, fun X X' A A' φ φ' h h' => supNorm_le fun s hs => ?_⟩
  obtain ⟨T, hST, hf, hf'⟩ := h.common_flow h'
  obtain ⟨hS, hS1, -⟩ := h.basic hlam
  obtain ⟨-, -, hF⟩ := diff_flow hf hf' (hS.trans hST)
  set d := distE0 N M S X X' A A' φ φ' with hd
  set w := ENNReal.ofReal (s ^ (1 / 8 : ℝ)) with hw
  have hw1 : w ≤ 1 :=
    ENNReal.ofReal_le_one.2 (Real.rpow_le_one hs.1.le (hs.2.trans hS1.le) (by norm_num))
  have he : (fun x : Plane => magField A (s, x) - magField A' (s, x)) =
      fun x => magField (fun z => A z - A' z) (s, x) := by
    funext x
    exact (hF (mem_slab.2 ⟨hs.1, hs.2.trans_lt hST⟩ : ((s, x) : HPlane) ∈ slab T)).symm
  rw [he]
  have hdAS : distAS M S A A' ≤ d := (le_distE0_parts N M S X X' A A' φ φ').1
  have hgrad : w * scaleNorm (Ioo s S) 2 (magDiffGrad A A') ≤ (10 * c : ℝ≥0) * d := by
    rcases eq_or_lt_of_le hs.2 with hsS | hsS
    · have h0 : scaleNorm (Ioo s S) 2 (magDiffGrad A A') = 0 := by
        have : heatMeasure (Ioo s S) = 0 := by
          rw [hsS, Ioo_self, heatMeasure, Measure.restrict_empty, withDensity_zero_left]
        rw [scaleNorm, this, eLpNorm_measure_zero]
      rw [h0, mul_zero]
      exact zero_le
    have h1 : scaleNorm (Ioo s S) 2 (magDiffGrad A A') ≤
        c * ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) * d :=
      (scaleNorm_mono_set Ioo_subset_Ico_self _ _).trans
        ((hc X X' A A' φ φ' h h').2.1 s ⟨hs.1, hsS⟩)
    have h2 : s ^ (1 / 8 : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) ≤ 10 := by
      have ht : 1 ≤ S / s := (one_le_div hs.1).2 hs.2
      have ht0 : 0 ≤ S / s := zero_le_one.trans ht
      have hl : 0 ≤ Real.log (S / s) := Real.log_nonneg ht
      have h3 := Real.log_le_rpow_div ht0 (ε := 1 / 8) (by norm_num)
      have h4 : Real.log (S / s) ^ (1 / 2 : ℝ) ≤ 1 + Real.log (S / s) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
        nlinarith only [hl]
      have h5 : s ^ (1 / 8 : ℝ) * (S / s) ^ (1 / 8 : ℝ) = S ^ (1 / 8 : ℝ) := by
        rw [← Real.mul_rpow hs.1.le ht0, mul_div_cancel₀ _ hs.1.ne']
      have h6 : S ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hS.le hS1.le (by norm_num)
      have h7 : s ^ (1 / 8 : ℝ) ≤ 1 :=
        Real.rpow_le_one hs.1.le (hs.2.trans hS1.le) (by norm_num)
      have h8 : 0 ≤ s ^ (1 / 8 : ℝ) := Real.rpow_nonneg hs.1.le _
      have h9 : 1 + Real.log (S / s) ^ (1 / 2 : ℝ) ≤ 2 + 8 * (S / s) ^ (1 / 8 : ℝ) := by
        linarith only [h3, h4]
      have := mul_le_mul_of_nonneg_left h9 h8
      nlinarith only [this, h5, h6, h7]
    refine (mul_le_mul' le_rfl h1).trans ?_
    have h3 : w * ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) ≤ 10 := by
      rw [hw, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal h2
    calc w * (c * ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) * d)
        = (w * ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ))) * (c * d) := by ring
      _ ≤ 10 * (c * d) := mul_le_mul' h3 le_rfl
      _ = (10 * c : ℝ≥0) * d := by push_cast; ring
  refine (mul_le_mul' le_rfl (slice_le hf hf' hST hs M)).trans ?_
  rw [mul_add]
  have h1 : w * (2 * distAS M S A A') ≤ 2 * d := by
    refine (mul_le_mul' hw1 (mul_le_mul' le_rfl hdAS)).trans_eq (one_mul _)
  rw [mul_left_comm w 2 (scaleNorm _ _ _)]
  refine (add_le_add h1 (mul_le_mul' le_rfl hgrad)).trans_eq ?_
  push_cast
  ring

end

end Magnetic
