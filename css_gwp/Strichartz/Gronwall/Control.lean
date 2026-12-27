module

public import css_gwp.Strichartz.Defs
public import css_gwp.Paradifferential.Defs
import css_gwp.Strichartz.Energy.Paths
import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Gauge.Potentials.Decomp
import css_gwp.Conservation.Conservation.Bounds
import css_gwp.Caloric.Energy
import css_gwp.Picard.Path.Basic
import css_gwp.Picard.Path.Bounded
import css_gwp.Picard.Path.Sup

/-!
# The control parameter `𝒞^♯` of a smooth solution

Section 8 of the paper. For a smooth solution of (dP-CSS) and a heat-time `s`, the function
`t ↦ 𝒞^♯(t, s)` agrees on `(0, T)` with a bounded measurable function, so its integral over
`(0, T)` is finite.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Magnetic.AffineBounds

variable {lam T S s : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

private theorem eLpNorm_top_eq_iSup {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : Continuous f) : eLpNorm f ⊤ volume = ⨆ x, ‖f x‖ₑ := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup]
  refine le_antisymm (essSup_le_of_ae_le _ (Eventually.of_forall fun x =>
    le_iSup (fun y => ‖f y‖ₑ) x)) (iSup_le fun x => ?_)
  have h1 : Dense {y : Plane | ‖f y‖ₑ ≤ essSup (fun y => ‖f y‖ₑ) volume} :=
    Measure.dense_of_ae (ENNReal.ae_le_essSup _)
  have h2 : IsClosed {y : Plane | ‖f y‖ₑ ≤ essSup (fun y => ‖f y‖ₑ) volume} :=
    isClosed_le hf.eNorm continuous_const
  have h3 := h2.closure_eq ▸ h1 x
  exact h3

/-- The supremum in `x` of a function continuous on the closed slab is a measurable function of
time, up to the values outside `[0, T]`. -/
private theorem exists_measurable_iSup {F : Type*} [NormedAddCommGroup F] (hT : 0 ≤ T)
    {f : HPlane → F} (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) :
    ∃ c : ℝ → ℝ≥0∞, Measurable c ∧ ∀ t ∈ Icc 0 T, c t = ⨆ x : Plane, ‖f (t, x)‖ₑ := by
  refine ⟨fun t => ⨆ x : Plane, ‖f ((projIcc 0 T hT t : ℝ), x)‖ₑ, ?_, fun t ht => ?_⟩
  · refine LowerSemicontinuous.measurable (lowerSemicontinuous_iSup fun x => ?_)
    refine Continuous.lowerSemicontinuous (Continuous.eNorm ?_)
    exact hf.comp_continuous ((continuous_subtypeVal.comp continuous_projIcc).prodMk
      continuous_const) fun t => ⟨(projIcc 0 T hT t).2, mem_univ x⟩
  · simp only [projIcc_of_mem hT ht]

/-- On `(0, T)` the control parameter `𝒞^♯(·, s)` is a bounded measurable function. -/
theorem IsSmoothDP.exists_cSharp_majorant (h : IsSmoothDP lam T S A φ X) (hT : 0 < T)
    (hS : 0 < S) (hs : s ∈ Icc 0 S) :
    ∃ (c : ℝ → ℝ≥0∞) (M : ℝ≥0), Measurable c ∧
      ∀ t ∈ Ioo 0 T, c t = cSharp S X φ t s ∧ c t ≤ M := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have h00 := h.isSmoothSolution_zero hT hS
  set a : Pot := paraPot A 0 with ha
  have hcb : ∀ k, CbPath T (a k) := fun k => h.cbPath_paraPot hT hS h0 k
  have hcurl : CbPath T fun z => sderiv 0 (a 1) z + -sderiv 1 (a 0) z := by
    have h1 : ∀ i k, CbPath T (sderiv i (a k)) := by
      intro i k
      have h2 := (hcb k).dSlab hT (some i)
      refine ⟨h2.1.congr (sderiv_eqOn_closed (hcb k).1 i), fun J => ?_⟩
      obtain ⟨M, hM⟩ := h2.2 J
      refine ⟨M, fun z hz => ?_⟩
      rw [iterD_congr (isOpen_slab_path T) (fun w hw =>
        sderiv_eqOn_closed (hcb k).1 i (slab_subset_closed T hw)) J hz]
      exact hM z hz
    exact (h1 0 1).add ((h1 1 0).clm_comp (-ContinuousLinearMap.id ℝ ℝ))
  -- the Gauss tension field
  set g : HPlane → ℝ := fun z => (1 - ‖φ (0, z)‖ ^ 2) / 2 -
    (sderiv 0 (a 1) z + -sderiv 1 (a 0) z) with hg
  have hφ0 : ContinuousOn (fun z : HPlane => φ (s, z)) (Icc 0 T ×ˢ univ) :=
    h.smooth_φ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z hz => ⟨hs, hz⟩
  have hgc : ContinuousOn g (Icc 0 T ×ˢ univ) := by
    have h1 : ContinuousOn (fun z : HPlane => φ (0, z)) (Icc 0 T ×ˢ univ) :=
      h.smooth_φ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun z hz => ⟨h0, hz⟩
    exact ((continuousOn_const.sub (h1.norm.pow 2)).div_const 2).sub hcurl.1.continuousOn
  have hG : ∀ t ∈ Icc 0 T, eLpNorm (X t 0).G ⊤ volume = ⨆ x : Plane, ‖g (t, x)‖ₑ := by
    intro t ht
    have hF := FEConfig.ae_eq_F_slice (Z := X t 0)
      (h00.smooth_A.of_le (WithTop.coe_le_coe.2 le_top)) ht (h00.slice_a t ht)
    have hae : (X t 0).G =ᵐ[volume] fun x => g (t, x) := by
      filter_upwards [hF] with x hx
      have hc : curv (sliceA (A.atS 0) t) (e 0) (e 1) x =
          sderiv 0 (a 1) (t, x) + -sderiv 1 (a 0) (t, x) := by
        have e1 : ∀ k : Fin 2, (fun y => sliceA (A.atS 0) t y (e k)) = fun y => a k (t, y) :=
          fun k => rfl
        simp only [curv, e1]
        rfl
      change gaussTension (X t 0).φ (X t 0).F x = g (t, x)
      simp only [gaussTension, hx, hg, hc]
      rw [h.slice_φ t ht 0 h0]
    have hgt : Continuous fun x : Plane => g (t, x) :=
      hgc.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩
    rw [eLpNorm_congr_ae hae, eLpNorm_top_eq_iSup hgt]
  have hΦ : ∀ t ∈ Icc 0 T, eLpNorm (dslice φ t s) ⊤ volume = ⨆ x : Plane, ‖φ (s, (t, x))‖ₑ := by
    intro t ht
    exact eLpNorm_top_eq_iSup (hφ0.comp_continuous (continuous_const.prodMk continuous_id)
      fun x => ⟨ht, mem_univ x⟩)
  obtain ⟨c1, hc1, e1⟩ := exists_measurable_iSup hT.le hgc
  obtain ⟨c2, hc2, e2⟩ := exists_measurable_iSup hT.le hφ0
  -- bounds
  obtain ⟨M1, hM1⟩ := hcurl.2 []
  obtain ⟨B, hB0, hB⟩ := h.exists_norm_boxDs_le hS []
  obtain ⟨B0, hB00, hB'⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 S, ∀ t ∈ Ioo 0 T, ∀ x : Plane,
      ‖φ (s, (t, x))‖ ≤ B := ⟨B, hB0, hB⟩
  set N1 : ℝ := (1 + B0 ^ 2) / 2 + M1 with hN1
  set M : ℝ≥0 := N1.toNNReal + B0.toNNReal ^ 2 + (S⁻¹).toNNReal with hM
  refine ⟨fun t => c1 t + c2 t ^ 2 + ENNReal.ofReal S⁻¹, M,
    (hc1.add (hc2.pow_const 2)).add measurable_const, fun t ht => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have heq : c1 t + c2 t ^ 2 + ENNReal.ofReal S⁻¹ = cSharp S X φ t s := by
    unfold cSharp
    rw [hG t ht', hΦ t ht', e1 t ht', e2 t ht']
  refine ⟨heq, ?_⟩
  have b1 : c1 t ≤ ENNReal.ofReal N1 := by
    rw [e1 t ht']
    refine iSup_le fun x => ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖sderiv 0 (a 1) (t, x) + -sderiv 1 (a 0) (t, x)‖ ≤ M1 := hM1 (t, x) ⟨ht, mem_univ x⟩
    have h2 : ‖φ (0, (t, x))‖ ≤ B0 := hB' 0 h0 t ht x
    have h3 : ‖(1 - ‖φ (0, (t, x))‖ ^ 2) / 2‖ ≤ (1 + B0 ^ 2) / 2 := by
      have h4 : ‖φ (0, (t, x))‖ ^ 2 ≤ B0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg ‖φ (0, (t, x))‖]
    exact (norm_sub_le _ _).trans (add_le_add h3 h1)
  have b2 : c2 t ≤ (B0.toNNReal : ℝ≥0∞) := by
    rw [e2 t ht']
    refine iSup_le fun x => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB' s hs t ht x)
  rw [hM, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_pow]
  exact add_le_add (add_le_add b1 (pow_le_pow_left₀ zero_le b2 2)) le_rfl

/-- `∫_0^T 𝒞^♯(t, s) dt` is finite for a smooth solution of (dP-CSS). -/
theorem IsSmoothDP.lintegral_cSharp_ne_top (h : IsSmoothDP lam T S A φ X) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) : ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≠ ⊤ := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioo_eq_empty (not_lt.2 hT)]
  obtain ⟨c, M, -, hc⟩ := h.exists_cSharp_majorant hT hS hs
  have h1 : ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ ∫⁻ _ in Ioo 0 T, (M : ℝ≥0∞) :=
    setLIntegral_mono measurable_const fun t ht => (hc t ht).1 ▸ (hc t ht).2
  refine (h1.trans_lt ?_).ne
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

end Magnetic
