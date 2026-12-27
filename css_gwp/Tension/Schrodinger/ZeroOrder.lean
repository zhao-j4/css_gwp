module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.MaximumPrinciple
import css_gwp.Magnetic.ExpGrowth
import css_gwp.Magnetic.HeatEquation.Slices
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Caloric.Existence.Tools

/-!
# Section 6: the zeroth order bound for a solution of the covariant heat equation

A smooth bounded solution of the covariant heat equation with zero initial data satisfies
`‖Ψ(s)‖₂ ≤ ∫₀^s ‖(𝐃_s - 𝐃^ℓ𝐃_ℓ)Ψ(r)‖₂ dr`, by the parabolic maximum principle.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

private theorem hasTrace_one_of_two {S : ℝ} (hS : 0 < S) {Ψ : HPlane → ℂ}
    (hΨ : ContDiffOn ℝ ∞ Ψ (slab S)) (h : HasTrace 2 Ψ 0) : HasTrace 1 Ψ 0 := by
  intro K hK
  set v : ℝ≥0∞ := volume.restrict K (univ : Set Plane) ^
    (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hv
  have hvt : v ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne
  have h2 := ENNReal.Tendsto.mul_const (h K hK) (Or.inr hvt)
  rw [zero_mul] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with r hr
  have hc : Continuous fun x : Plane => Ψ (r, x) - (0 : Plane → ℂ) x := by
    have := (contDiff_slice hΨ hr).continuous
    exact this.sub continuous_const
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hc.aestronglyMeasurable.restrict

/-- **The zeroth order bound**: a smooth bounded function with zero trace satisfies
`‖Ψ(s)‖₂ ≤ ∫₀^s ‖(𝐃_s - 𝐃^ℓ𝐃_ℓ)Ψ(r)‖₂ dr`. -/
theorem eLpNorm_two_le_lintegral_parOp {S s M : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    {Ψ : HPlane → ℂ} (hA : ContDiffOn ℝ ∞ A (slab S)) (hΨ : ContDiffOn ℝ ∞ Ψ (slab S))
    (hb : ∀ z ∈ slab S, ‖Ψ z‖ ≤ M) (htr : HasTrace 2 Ψ 0) (hs : s ∈ Ioo 0 S) :
    eLpNorm (fun x : Plane => Ψ (s, x)) 2 volume ≤
      ∫⁻ r in Ioo 0 s, eLpNorm (fun x : Plane => parOp A Ψ (r, x)) 2 volume := by
  have hS : 0 < S := hs.1.trans hs.2
  have hΩ := isOpen_slab S
  have hslab : MeasurableSet (slab S) := hΩ.measurableSet
  have hgrowth : ExpGrowth S Ψ := by
    refine expGrowth_of_eLpNorm (p := ⊤) le_top
      (hΨ.continuousOn.aestronglyMeasurable hslab) ?_
    refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ => ENNReal.ofReal M)
      fun σ hσ => ?_).trans_lt ?_
    · refine (eLpNorm_le_of_ae_bound (C := M)
        (contDiff_slice hΨ hσ).continuous.aestronglyMeasurable
        (Eventually.of_forall fun y => hb (σ, y) ⟨hσ, mem_univ y⟩)).trans ?_
      simp
    · rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hNc : ContinuousOn (parOp A Ψ) (slab S) := (contDiffOn_parOp hΩ hA hΨ).continuousOn
  set N : HPlane → ℂ := (slab S).indicator (parOp A Ψ) with hN
  have hNm : Measurable N := by
    classical
    have := hNc.measurable_piecewise (g := fun _ => 0) continuousOn_const hslab
    rwa [hN, ← piecewise_eq_indicator]
  have hNeq : ∀ r ∈ Ioo 0 s, (fun y : Plane => parOp A Ψ (r, y)) = fun y => N (r, y) := by
    intro r hr
    funext y
    rw [hN, indicator_of_mem]
    exact ⟨⟨hr.1, hr.2.trans hs.2⟩, mem_univ y⟩
  set G : ℝ → Plane → ℝ≥0∞ := fun r => heatL (s - r) (fun y => ‖N (r, y)‖ₑ) with hG
  have hGm : Measurable (Function.uncurry G) := by
    have hk : Measurable fun q : (ℝ × Plane) × Plane =>
        ENNReal.ofReal (heatKernel (s - q.1.1) (q.1.2 - q.2)) * ‖N (q.1.1, q.2)‖ₑ := by
      refine Measurable.mul (ENNReal.measurable_ofReal.comp ?_)
        (hNm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).eNorm
      unfold heatKernel
      fun_prop
    exact hk.lintegral_prod_right'
  have hpt : ∀ x : Plane, ‖Ψ (s, x)‖ₑ ≤ ∫⁻ r in Ioo 0 s, G r x := by
    intro x
    have h := parabolic_maximum_principle (Φ₀ := 0) (contDiffOn_infty.1 hA 1)
      (contDiffOn_infty.1 hΨ 2) hgrowth (hasTrace_one_of_two hS hΨ htr) hs x
    have h0 : heatL s (fun y => ‖(0 : Plane → ℂ) y‖ₑ) x = 0 := by
      simp [heatL]
    rw [h0, zero_add] at h
    refine h.trans_eq (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_)
    simp only [hG]
    exact congrArg (fun f : Plane → ℂ => heatL (s - r) (fun y => ‖f y‖ₑ) x) (hNeq r hr)
  have h1 : eLpNorm (fun x : Plane => Ψ (s, x)) 2 volume ≤
      eLpNorm (fun x => ∫⁻ r in Ioo 0 s, G r x) 2 volume := by
    refine eLpNorm_mono_eNorm_ae (contDiff_slice hΨ hs).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [eNorm_eq_self]
    exact hpt x
  refine h1.trans ((Existence.eLpNorm_lintegral_le hGm.aemeasurable ENNReal.one_lt_two
    ENNReal.ofNat_ne_top).trans ?_)
  refine setLIntegral_mono' (μ := volume) measurableSet_Ioo fun r hr => ?_
  have hNr : Measurable fun y : Plane => ‖N (r, y)‖ₑ :=
    (hNm.comp measurable_prodMk_left).eNorm
  refine (Existence.eLpNorm_heatL_le (sub_pos.2 hr.2) hNr.aemeasurable one_le_two
    ENNReal.ofNat_ne_top).trans ?_
  rw [hNeq r hr]
  refine eLpNorm_mono_eNorm_ae hNr.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [eNorm_eq_self]

end Magnetic
