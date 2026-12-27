module

public import css_gwp.Caloric.Defs
import css_gwp.Magnetic.Parabolic.Norms
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Low-high interpolation

The `L^p_{ds/s}(0, S)` norm is bounded by a weighted supremum on `(0, s₀)` and by the
`L^q_{ds/s}` norm on `(s₀, S)`, with a logarithmic loss.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `∫₀^t s^{a-1} ds = t^a / a` for `a > 0`, as a lower integral. -/
theorem lintegral_Ioo_rpow_sub_one {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ (a - 1)) = ENNReal.ofReal (t ^ a / a) := by
  have hint : IntegrableOn (fun s : ℝ => s ^ (a - 1)) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => Real.rpow_nonneg hs.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

/-- `‖s^γ‖_{L^p_{ds/s}(0, s₀)} ≤ max(1, 1/γ) s₀^γ`, uniformly in `1 ≤ p ≤ ∞`. -/
theorem scaleNorm_rpow_le {γ s₀ : ℝ} (hγ : 0 < γ) (hs₀ : 0 < s₀) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    scaleNorm (Ioo 0 s₀) p (fun s => ENNReal.ofReal (s ^ γ)) ≤
      ENNReal.ofReal (max 1 γ⁻¹) * ENNReal.ofReal (s₀ ^ γ) := by
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (s ^ γ) := by fun_prop
  have hC : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 γ⁻¹) :=
    ENNReal.one_le_ofReal.2 (le_max_left _ _)
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [scaleNorm, eLpNorm_exponent_top hm.aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_eNorm_bound (C := ENNReal.ofReal (s₀ ^ γ)) ?_).trans
      (le_mul_of_one_le_left' hC)
    refine (heatMeasure_absolutelyContinuous _).ae_le
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
    rw [eNorm_eq_self]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hs.1.le hs.2.le hγ.le)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hr : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hptop hp
    set r := p.toReal with hrdef
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hγr : 0 < γ * r := mul_pos hγ hr0
    have hI : ∫⁻ s, ‖ENNReal.ofReal (s ^ γ)‖ₑ ^ r ∂heatMeasure (Ioo 0 s₀) =
        ENNReal.ofReal (s₀ ^ (γ * r) / (γ * r)) := by
      rw [lintegral_heatMeasure (by fun_prop), ← lintegral_Ioo_rpow_sub_one hγr hs₀.le]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      simp only [eNorm_eq_self]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs.1.le _) hr0.le,
        ← Real.rpow_mul hs.1.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _),
        Real.rpow_sub_one hs.1.ne', div_eq_mul_inv]
    rw [scaleNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hm.aestronglyMeasurable,
      ← hrdef, hI, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_left _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hkey : s₀ ^ (γ * r) / (γ * r) = (s₀ ^ γ) ^ r * (γ * r)⁻¹ := by
      rw [← Real.rpow_mul hs₀.le, div_eq_mul_inv]
    rw [hkey, Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.rpow_rpow_inv (by positivity) hr0.ne', mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (γ * r)⁻¹ ≤ max 1 γ⁻¹ :=
      (inv_anti₀ hγ (le_mul_of_one_le_right hγ.le hr)).trans (le_max_right _ _)
    calc (γ * r)⁻¹ ^ r⁻¹ ≤ (max 1 γ⁻¹) ^ r⁻¹ :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ ≤ (max 1 γ⁻¹) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (inv_le_one_of_one_le₀ hr)
      _ = max 1 γ⁻¹ := Real.rpow_one _

/-- The measure `ds/s` of `(s₀, S)` is `log (S / s₀)`. -/
theorem heatMeasure_Ioo_univ {s₀ S : ℝ} (hs₀ : 0 < s₀) (hS : s₀ ≤ S) :
    heatMeasure (Ioo s₀ S) univ = ENNReal.ofReal (Real.log (S / s₀)) := by
  have hS0 : 0 < S := hs₀.trans_le hS
  have h0 : (0 : ℝ) ∉ uIcc s₀ S := by
    rw [uIcc_of_le hS]
    exact fun h => absurd h.1 (not_le.2 hs₀)
  have hint : IntegrableOn (fun s : ℝ => s⁻¹) (Ioc s₀ S) := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).1
      (intervalIntegral.intervalIntegrable_inv (fun x hx h => h0 (h ▸ hx)) continuousOn_id)
  rw [heatMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
        inv_nonneg.2 (hs₀.trans hs.1).le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hS,
    integral_inv_of_pos hs₀ hS0]

/-- The norm of `L^p_{ds/s}(0, S)` splits at any point `s₀ ∈ (0, S)`. -/
theorem scaleNorm_le_split {s₀ S : ℝ} (hs₀ : 0 < s₀) (hS : s₀ ≤ S) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : ℝ → ℝ≥0∞) :
    scaleNorm (Ioo 0 S) p f ≤ scaleNorm (Ioo 0 s₀) p f + scaleNorm (Ioo s₀ S) p f := by
  have h1 : (heatMeasure (Ioo 0 S)).restrict (Iio s₀) = heatMeasure (Ioo 0 s₀) := by
    have hset : Iio s₀ ∩ Ioo 0 S = Ioo 0 s₀ := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le hS⟩⟩
    rw [heatMeasure, heatMeasure, restrict_withDensity measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hset]
  have h2 : (heatMeasure (Ioo 0 S)).restrict (Iio s₀)ᶜ = heatMeasure (Ioo s₀ S) := by
    have hset : Ici s₀ ∩ Ioo 0 S = Ico s₀ S := by
      ext x
      simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs₀.trans_le h.1, h.2⟩⟩
    rw [compl_Iio, heatMeasure, heatMeasure, restrict_withDensity measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, hset,
      Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := s₀) (b := S)).symm]
  calc scaleNorm (Ioo 0 S) p f
      = eLpNorm ((Iio s₀).indicator f + (Iio s₀)ᶜ.indicator f) p (heatMeasure (Ioo 0 S)) := by
        rw [indicator_self_add_compl]
        rfl
    _ ≤ eLpNorm ((Iio s₀).indicator f) p (heatMeasure (Ioo 0 S)) +
          eLpNorm ((Iio s₀)ᶜ.indicator f) p (heatMeasure (Ioo 0 S)) := eLpNorm_add_le hp
    _ = scaleNorm (Ioo 0 s₀) p f + scaleNorm (Ioo s₀ S) p f := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iio.nullMeasurableSet,
          eLpNorm_indicator_eq_eLpNorm_restrict
            (measurableSet_Iio (a := s₀)).compl.nullMeasurableSet, h1, h2]
        rfl

/-- Low-high interpolation (`lem:low-high-inter`): for `γ > 0` and `1 ≤ p ≤ q ≤ ∞`,
`‖f‖_{L^p_{ds/s}(0,S)} ≤ C s₀^γ ‖s^{-γ} f‖_{L^∞(0,s₀)}
  + log^{1/p - 1/q}(S/s₀) ‖f‖_{L^q_{ds/s}(s₀,S)}`. The constant depends only on `γ`. -/
theorem low_high_interpolation {γ : ℝ} (hγ : 0 < γ) : ∃ C : ℝ≥0, ∀ (S s₀ : ℝ) (p q : ℝ≥0∞)
    (f : ℝ → ℝ≥0∞), 1 ≤ p → p ≤ q → 0 < s₀ → s₀ < S → AEMeasurable f (volume.restrict (Ioo 0 S)) →
    scaleNorm (Ioo 0 S) p f ≤
      C * ENNReal.ofReal (s₀ ^ γ) * supNorm (Ioo 0 s₀) (fun s => ENNReal.ofReal (s ^ (-γ)) * f s) +
        ENNReal.ofReal (Real.log (S / s₀) ^ ((p⁻¹).toReal - (q⁻¹).toReal)) *
          scaleNorm (Ioo s₀ S) q f := by
  refine ⟨(max 1 γ⁻¹).toNNReal, fun S s₀ p q f hp hpq hs₀ hsS hf => ?_⟩
  set M := supNorm (Ioo 0 s₀) (fun s => ENNReal.ofReal (s ^ (-γ)) * f s) with hM
  have hsplit := scaleNorm_le_split hs₀ hsS.le hp f
  refine hsplit.trans (add_le_add ?_ ?_)
  · have hpt : ∀ s ∈ Ioo 0 s₀, f s ≤ M * ENNReal.ofReal (s ^ γ) := by
      intro s hs
      have h1 : ENNReal.ofReal (s ^ (-γ)) * f s ≤ M :=
        le_supNorm (g := fun s => ENNReal.ofReal (s ^ (-γ)) * f s) hs
      have h2 : ENNReal.ofReal (s ^ γ) * ENNReal.ofReal (s ^ (-γ)) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1,
          add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      calc f s = ENNReal.ofReal (s ^ γ) * (ENNReal.ofReal (s ^ (-γ)) * f s) := by
            rw [← mul_assoc, h2, one_mul]
        _ ≤ M * ENNReal.ofReal (s ^ γ) := by
            rw [mul_comm M]
            gcongr
    have hmono : scaleNorm (Ioo 0 s₀) p f ≤
        scaleNorm (Ioo 0 s₀) p (fun s => M * ENNReal.ofReal (s ^ γ)) :=
      scaleNorm_mono measurableSet_Ioo (hf.mono_set (Ioo_subset_Ioo_right hsS.le)) hpt
    refine hmono.trans ?_
    have hconst : scaleNorm (Ioo 0 s₀) p (fun s => M * ENNReal.ofReal (s ^ γ)) ≤
        M * scaleNorm (Ioo 0 s₀) p (fun s => ENNReal.ofReal (s ^ γ)) := by
      rcases eq_or_ne M ⊤ with htop | htop
      · by_cases h0 : scaleNorm (Ioo 0 s₀) p (fun s => ENNReal.ofReal (s ^ γ)) = 0
        · rw [scaleNorm, eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne'] at h0
          have h1 : (fun s => M * ENNReal.ofReal (s ^ γ)) =ᵐ[heatMeasure (Ioo 0 s₀)] 0 :=
            h0.mono fun s hs => by
              simp only [Pi.zero_apply] at hs ⊢
              rw [hs, mul_zero]
          rw [scaleNorm, eLpNorm_congr_ae h1, eLpNorm_zero]
          exact zero_le
        · rw [htop, ENNReal.top_mul h0]
          exact le_top
      · lift M to ℝ≥0 using htop with m
        exact scaleNorm_const_mul_le m (by fun_prop)
    refine hconst.trans ?_
    refine (mul_le_mul' le_rfl (scaleNorm_rpow_le hγ hs₀ hp)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal]
    ring
  · have hm : AEStronglyMeasurable f (heatMeasure (Ioo s₀ S)) :=
      ((hf.mono_set (Ioo_subset_Ioo_left hs₀.le)).mono_ac
        (heatMeasure_absolutelyContinuous _)).aestronglyMeasurable
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hm
    rw [heatMeasure_Ioo_univ hs₀ hsS.le] at h
    have hlog : 0 ≤ Real.log (S / s₀) := Real.log_nonneg ((one_le_div hs₀).2 hsS.le)
    have he : 1 / p.toReal - 1 / q.toReal = (p⁻¹).toReal - (q⁻¹).toReal := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv, one_div, one_div]
    have he0 : 0 ≤ (p⁻¹).toReal - (q⁻¹).toReal := by
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      refine sub_nonneg.2 (ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hp0) ?_)
      exact ENNReal.inv_le_inv.2 hpq
    rw [he, ENNReal.ofReal_rpow_of_nonneg hlog he0, mul_comm] at h
    exact h

end Magnetic
