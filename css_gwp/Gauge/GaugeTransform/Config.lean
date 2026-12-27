module

public import css_gwp.Caloric.GeneralMetric.Transform
public import css_gwp.Caloric.GeneralRegularisation
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Gauge transforms of finite-energy configurations by smooth gauge functions

A smooth gauge function `θ` with `∇θ ∈ L⁴` and `∇²θ ∈ L²` defines a `Gauge`. The transform
`gaugeConfig Y θ` of a smooth configuration is smooth, and the distance `distE` of two
configurations increases by a controlled amount if only one of them is transformed.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {θ : Plane → ℝ} {Y Z : FEConfig}

/-- The `Gauge` defined by a smooth gauge function. -/
@[expose] noncomputable def IsSmoothGauge.toGauge (h : IsSmoothGauge θ) : Gauge where
  χ := θ
  dχ k x := fderiv ℝ θ x (e k)
  ddχ j k x := fderiv ℝ (fun y => fderiv ℝ θ y (e k)) x (e j)
  weak_d k := hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
    (h.smooth.of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e k)
  weak_dd j k := hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
    (((h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (m := 1)
      (by exact_mod_cast le_top)).contDiffOn (e j)
  memLp_d := h.memLp_d
  memLp_dd := h.memLp_dd

/-- `gaugeConfig Y θ` is the gauge transform of `Y`. -/
theorem isGaugeTransform_gaugeConfig (Y : FEConfig) (h : IsSmoothGauge θ) :
    IsGaugeTransform h.toGauge Y (gaugeConfig Y θ h) :=
  ⟨fun _ => EventuallyEq.rfl, EventuallyEq.rfl⟩

/-- Gauge transforms of smooth configurations are smooth configurations. -/
theorem IsSmoothConfig.gaugeConfig (hY : IsSmoothConfig Y) (h : IsSmoothGauge θ) :
    IsSmoothConfig (Magnetic.gaugeConfig Y θ h) := by
  obtain ⟨U, hU, hU2⟩ := hY.scalar
  obtain ⟨V, hV0, hV, hV2⟩ := hY.mag
  have hmem : ∀ J : List (Fin 2), ∀ K, IsCompact K → MemLp (U J) 2 (volume.restrict K) := by
    intro J K hK
    rcases eq_or_ne J [] with rfl | hJ
    · rw [(hU 0).nil]
      exact Y.memLp_restrict_φ K hK
    · exact (hU2 J hJ).restrict K
  refine ⟨⟨fun J x => cphase θ x * U J x, fun N => ⟨?_, fun j J hJ => ?_⟩, fun J hJ => ?_⟩,
    ⟨V, ?_, hV, hV2⟩⟩
  · funext x
    rw [(hU N).nil]
    rfl
  · exact h.toGauge.hasWeakCovD_phase (Y.memLp_a j) (hmem J) ((hU N).cons j J hJ)
  · refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    rw [eLpNorm_cphase_mul h.smooth.continuous (hU2 J hJ).aestronglyMeasurable 2]
    exact (hU2 J hJ).eLpNorm_lt_top
  · rw [gaugeConfig_F]
    exact hV0

/-! ### The distance -/

/-- `‖f + g‖_{L² + L^∞} ≤ ‖f‖_{L² + L^∞} + ‖g₁‖_{L²} + ‖g - g₁‖_{L^∞}`. -/
private lemma normL2Linf_add_le_mid (f g g₁ : Plane → ℂ) :
    normL2Linf (fun x => f x + g x) ≤
      normL2Linf f + (eLpNorm g₁ 2 volume + eLpNorm (fun x => g x - g₁ x) ⊤ volume) := by
  unfold normL2Linf
  rw [ENNReal.iInf_add]
  refine le_iInf fun b => (iInf_le _ (fun x => b x + g₁ x)).trans ?_
  have e1 : (fun x => f x + g x - (b x + g₁ x)) =
      (fun x => f x - b x) + fun x => g x - g₁ x := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [e1]
  have h1 : eLpNorm (fun x => b x + g₁ x) 2 volume ≤
      eLpNorm b 2 volume + eLpNorm g₁ 2 volume := eLpNorm_add_le one_le_two
  have h2 : eLpNorm ((fun x => f x - b x) + fun x => g x - g₁ x) ⊤ volume ≤
      eLpNorm (fun x => f x - b x) ⊤ volume + eLpNorm (fun x => g x - g₁ x) ⊤ volume :=
    eLpNorm_add_le le_top
  refine (add_le_add h1 h2).trans_eq ?_
  ring

/-- Multiplication by a phase does not increase the `L² + L^∞` norm. -/
private lemma normL2Linf_cphase_le (hθ : Continuous θ) (f : Plane → ℂ) :
    normL2Linf (fun x => cphase θ x * f x) ≤ normL2Linf f := by
  have hc : Continuous (cphase θ) := by unfold cphase; fun_prop
  have key : ∀ (g : Plane → ℂ) (p : ℝ≥0∞),
      eLpNorm (fun x => cphase θ x * g x) p volume ≤ eLpNorm g p volume := by
    intro g p
    by_cases hg : AEStronglyMeasurable g volume
    · exact (eLpNorm_cphase_mul hθ hg p).le
    · rw [eLpNorm_of_not_aestronglyMeasurable hg]
      exact le_top
  refine le_iInf fun b => (iInf_le _ (fun x => cphase θ x * b x)).trans ?_
  have e1 : (fun x => cphase θ x * f x - cphase θ x * b x) =
      fun x => cphase θ x * (f x - b x) := by
    funext x
    rw [mul_sub]
  rw [e1]
  exact add_le_add (key _ _) (key _ _)

/-- `|e^{iθ} - 1| ≤ |θ|`. -/
private lemma norm_cphase_sub_one_le {c : ℝ} {x : Plane} (hc : |θ x| ≤ c) :
    ‖cphase θ x - 1‖ ≤ c := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ x)
  rw [Real.norm_eq_abs] at h
  exact h.trans hc

/-- `‖(e^{iθ} - 1) g‖_{L^p} ≤ sup |θ| ‖g‖_{L^p}`. -/
private lemma eLpNorm_cphase_sub_one_mul_le (hθ : Continuous θ) {c : ℝ} (hc : ∀ x, |θ x| ≤ c)
    {g : Plane → ℂ} (hg : AEStronglyMeasurable g volume) (p : ℝ≥0∞) :
    eLpNorm (fun x => (cphase θ x - 1) * g x) p volume ≤
      ENNReal.ofReal c * eLpNorm g p volume := by
  have hcont : Continuous (cphase θ) := by unfold cphase; fun_prop
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hcont.sub continuous_const).aestronglyMeasurable.mul hg)
    (Eventually.of_forall fun x => ?_) p
  change ‖(cphase θ x - 1) * g x‖ ≤ c * ‖g x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_cphase_sub_one_le (hc x)) (norm_nonneg _)

/-- The part of `φ` where `|φ| > 2` is in `L²`, and the rest is bounded. -/
private lemma exists_split (Z : FEConfig) : ∃ g : Plane → ℂ, MemLp g 2 volume ∧
    AEStronglyMeasurable (fun x => Z.φ x - g x) volume ∧ ∀ x, ‖Z.φ x - g x‖ ≤ 2 := by
  have hm : AEStronglyMeasurable Z.φ volume := by
    obtain ⟨-, hW⟩ := Z.weak_Dφ 0
    exact (locallyIntegrableOn_univ.1 hW.1).aestronglyMeasurable
  set g : Plane → ℂ := fun x => if 2 < ‖Z.φ x‖ then Z.φ x else 0 with hg
  have hgm : AEStronglyMeasurable g volume := by
    have h1 : AEMeasurable Z.φ volume := hm.aemeasurable
    have h2 : Measurable fun z : ℂ => if 2 < ‖z‖ then z else 0 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_norm) measurable_id
        measurable_const
    exact (h2.comp_aemeasurable h1).aestronglyMeasurable
  refine ⟨g, ?_, hm.sub hgm, fun x => ?_⟩
  · refine Z.memLp_charge.mono hgm (Eventually.of_forall fun x => ?_)
    simp only [hg]
    split_ifs with h
    · have h1 : ‖Z.φ x‖ ≤ ‖Z.φ x‖ ^ 2 - 1 := by nlinarith
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact h1.trans (le_abs_self _)
    · simp
  · simp only [hg]
    split_ifs with h
    · simp
    · rw [sub_zero]
      exact not_lt.1 h

/-- The distance from `e^{iθ}·Y` to `Z` is small if `Y` is close to `Z` and `θ`, `∇θ`, `∇²θ` are
small. The constant only depends on `Z`. -/
theorem exists_distE_gaugeConfig_le (Z : FEConfig) : ∃ K : ℝ≥0, ∀ (Y : FEConfig)
    (θ : Plane → ℝ) (h : IsSmoothGauge θ) (c : ℝ), 0 ≤ c → (∀ x, |θ x| ≤ c) →
    distE (gaugeConfig Y θ h) Z ≤ distE Y Z +
      (K * ENNReal.ofReal c +
        ∑ k, eLpNorm (fun x => fderiv ℝ θ x (e k)) 4 volume +
        ∑ j, ∑ k, eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ θ y (e k)) x (e j)) 2 volume) := by
  obtain ⟨g, hg, hgm, hgb⟩ := exists_split Z
  set K : ℝ≥0∞ := (∑ j, eLpNorm (Z.Dφ j) 2 volume) + (eLpNorm g 2 volume + 2) with hK
  have hKt : K ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.add_ne_top.2 ⟨hg.eLpNorm_lt_top.ne, by simp⟩⟩
    exact ENNReal.sum_ne_top.2 fun j _ => (Z.memLp_Dφ j).eLpNorm_lt_top.ne
  refine ⟨K.toNNReal, fun Y θ h c hc0 hc => ?_⟩
  rw [ENNReal.coe_toNNReal hKt]
  have hθ := h.smooth.continuous
  have hcont : Continuous (cphase θ) := by unfold cphase; fun_prop
  have hD : distDφ (gaugeConfig Y θ h) Z ≤
      distDφ Y Z + ENNReal.ofReal c * ∑ j, eLpNorm (Z.Dφ j) 2 volume := by
    unfold distDφ
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have e1 : (fun x => (gaugeConfig Y θ h).Dφ j x - Z.Dφ j x) =
        (fun x => cphase θ x * (Y.Dφ j x - Z.Dφ j x)) +
          fun x => (cphase θ x - 1) * Z.Dφ j x := by
      funext x
      change cphase θ x * Y.Dφ j x - Z.Dφ j x = _
      simp only [Pi.add_apply]
      ring
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · exact (eLpNorm_cphase_mul hθ ((Y.memLp_Dφ j).aestronglyMeasurable.sub
        (Z.memLp_Dφ j).aestronglyMeasurable) 2).le
    · exact eLpNorm_cphase_sub_one_mul_le hθ hc (Z.memLp_Dφ j).aestronglyMeasurable 2
  have hG : distG (gaugeConfig Y θ h) Z = distG Y Z := by
    unfold distG
    rw [gaugeConfig_G]
    rfl
  have hA : distA (gaugeConfig Y θ h) Z ≤ distA Y Z +
      (∑ k, eLpNorm (fun x => fderiv ℝ θ x (e k)) 4 volume +
        ∑ j, ∑ k, eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ θ y (e k)) x (e j)) 2 volume) := by
    unfold distA
    have h1 : ∑ k, eLpNorm (fun x => (gaugeConfig Y θ h).a k x - Z.a k x) 4 volume ≤
        ∑ k, eLpNorm (fun x => Y.a k x - Z.a k x) 4 volume +
          ∑ k, eLpNorm (fun x => fderiv ℝ θ x (e k)) 4 volume := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have e1 : (fun x => (gaugeConfig Y θ h).a k x - Z.a k x) =
          (fun x => Y.a k x - Z.a k x) + fun x => fderiv ℝ θ x (e k) := by
        funext x
        change Y.a k x + fderiv ℝ θ x (e k) - Z.a k x = _
        simp only [Pi.add_apply]
        ring
      rw [e1]
      exact eLpNorm_add_le (by norm_num)
    have h2 : ∑ j, ∑ k, eLpNorm (fun x => (gaugeConfig Y θ h).da j k x - Z.da j k x) 2 volume ≤
        ∑ j, ∑ k, eLpNorm (fun x => Y.da j k x - Z.da j k x) 2 volume +
          ∑ j, ∑ k, eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ θ y (e k)) x (e j)) 2
            volume := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have e1 : (fun x => (gaugeConfig Y θ h).da j k x - Z.da j k x) =
          (fun x => Y.da j k x - Z.da j k x) +
            fun x => fderiv ℝ (fun y => fderiv ℝ θ y (e k)) x (e j) := by
        funext x
        change Y.da j k x + fderiv ℝ (fun y => fderiv ℝ θ y (e k)) x (e j) - Z.da j k x = _
        simp only [Pi.add_apply]
        ring
      rw [e1]
      exact eLpNorm_add_le one_le_two
    refine (add_le_add h1 h2).trans_eq ?_
    ring
  have hφ : normL2Linf (fun x => (gaugeConfig Y θ h).φ x - Z.φ x) ≤
      normL2Linf (fun x => Y.φ x - Z.φ x) +
        ENNReal.ofReal c * (eLpNorm g 2 volume + 2) := by
    have e1 : (fun x => (gaugeConfig Y θ h).φ x - Z.φ x) =
        fun x => cphase θ x * (Y.φ x - Z.φ x) + (cphase θ x - 1) * Z.φ x := by
      funext x
      change cphase θ x * Y.φ x - Z.φ x = _
      ring
    have e2 : (fun x => (cphase θ x - 1) * Z.φ x - (cphase θ x - 1) * g x) =
        fun x => (cphase θ x - 1) * (Z.φ x - g x) := by
      funext x
      ring
    rw [e1]
    refine (normL2Linf_add_le_mid _ _ (fun x => (cphase θ x - 1) * g x)).trans
      (add_le_add (normL2Linf_cphase_le hθ _) ?_)
    rw [mul_add]
    refine add_le_add (eLpNorm_cphase_sub_one_mul_le hθ hc hg.aestronglyMeasurable 2) ?_
    rw [e2]
    refine (eLpNorm_cphase_sub_one_mul_le hθ hc hgm ⊤).trans (mul_le_mul' le_rfl ?_)
    rw [eLpNorm_exponent_top hgm]
    refine (eLpNormEssSup_le_of_ae_bound (C := 2) (Eventually.of_forall hgb)).trans ?_
    simp
  unfold distE
  rw [hG]
  refine (add_le_add (add_le_add (add_le_add hD le_rfl) hA) hφ).trans_eq ?_
  rw [hK]
  ring

end Magnetic
