module

public import css_gwp.Magnetic.HeatEquation.Duhamel
public import css_gwp.Magnetic.HeatEquation.Trace
public import css_gwp.Magnetic.HeatEquation.Unique

/-!
# The linear heat equation in the sense of distributions

Existence (`isHeatSolution_heat`, `isHeatSolution_duhamel`), uniqueness under Tychonoff's growth
condition (`IsHeatSolution.unique`), the Duhamel representation
(`IsHeatSolution.eq_heat_add_duhamel`), and the passage from the `L¹_loc` trace to the weak
formulation up to `s = 0` (`isHeatSolution_of_hasTrace`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

/-- **Duhamel representation**: if `4cS < 1`, `e^{-c|y|²}Φ₀ ∈ L¹(ℝ²)` and
`e^{-c|y|²}N ∈ L¹((0, S) × ℝ²)`, then a distributional solution of `(∂_s - Δ)Φ = N` with data `Φ₀`
and Gaussian growth is `e^{sΔ}Φ₀ + ∫₀^s e^{(s-s')Δ}N(s') ds'` almost everywhere. -/
theorem IsHeatSolution.eq_heat_add_duhamel {S c : ℝ} (hS : 0 < S) (hc : 4 * c * S < 1)
    {Φ₀ : Plane → ℂ} {N Φ : HPlane → ℂ}
    (h₀ : Integrable fun y => Real.exp (-c * ‖y‖ ^ 2) • Φ₀ y)
    (hN : IntegrableOn (fun z => Real.exp (-c * ‖z.2‖ ^ 2) • N z) (slab S))
    (h : IsHeatSolution S Φ₀ N Φ) (hg : GaussGrowth S Φ) :
    Φ =ᵐ[volume.restrict (slab S)] fun z => heat z.1 Φ₀ z.2 + duhamel N z := by
  obtain ⟨h1, g1, -⟩ := isHeatSolution_heat hS hc h₀
  obtain ⟨h2, g2, -⟩ := isHeatSolution_duhamel hS hc hN
  set H : HPlane → ℂ := fun z => heat z.1 Φ₀ z.2 with hH
  have hsum : IsHeatSolution S Φ₀ N (fun z => H z + duhamel N z) := by
    refine ⟨h.data, h.forcing, fun T hT K hK => Integrable.add (h1.sol T hT K hK)
      (h2.sol T hT K hK), fun η hη hηc hηS => ?_⟩
    have hκ : Continuous (bwdHeatOp η) := continuous_bwdHeatOp hη
    have hκc : HasCompactSupport (bwdHeatOp η) :=
      HasCompactSupport.intro hηc fun z hz => bwdHeatOp_eq_zero hz
    have hκS : tsupport (bwdHeatOp η) ⊆ Iio S ×ˢ univ :=
      (closure_minimal (fun z hz => by
        by_contra hz'
        exact hz (bwdHeatOp_eq_zero hz')) (isClosed_tsupport η)).trans hηS
    have i1 : IntegrableOn (fun z => bwdHeatOp η z • H z) (slab S) :=
      integrableOn_smul_of_locIntegrableToZero hS h1.sol hκ hκc hκS
    have i2 : IntegrableOn (fun z => bwdHeatOp η z • duhamel N z) (slab S) :=
      integrableOn_smul_of_locIntegrableToZero hS h2.sol hκ hκc hκS
    have e1 : ∫ z in slab S, bwdHeatOp η z • H z = ∫ x, η (0, x) • Φ₀ x := by
      have := h1.eq η hη hηc hηS
      simp only [Pi.zero_apply, smul_zero, integral_zero, add_zero] at this
      exact this
    have e2 : ∫ z in slab S, bwdHeatOp η z • duhamel N z = ∫ z in slab S, η z • N z := by
      have := h2.eq η hη hηc hηS
      simp only [Pi.zero_apply, smul_zero, integral_zero, zero_add] at this
      exact this
    change ∫ z in slab S, bwdHeatOp η z • (H z + duhamel N z) = _
    simp only [smul_add]
    rw [integral_add i1 i2, e1, e2]
  have hgsum : GaussGrowth S (fun z => H z + duhamel N z) := by
    obtain ⟨c1, k1⟩ := g1
    obtain ⟨c2, k2⟩ := g2
    refine ⟨max c1 c2, ?_⟩
    have hw : ∀ (a : ℝ), a ≤ max c1 c2 → ∀ z : HPlane,
        ENNReal.ofReal (Real.exp (-(max c1 c2) * ‖z.2‖ ^ 2)) ≤
          ENNReal.ofReal (Real.exp (-a * ‖z.2‖ ^ 2)) := fun a ha z =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg _)))
    have hm : AEMeasurable (fun z : HPlane =>
        ENNReal.ofReal (Real.exp (-(max c1 c2) * ‖z.2‖ ^ 2)) * ‖H z‖ₑ)
        (volume.restrict (slab S)) := by
      have hHm : AEStronglyMeasurable H (volume.restrict (slab S)) :=
        (stronglyMeasurable_heat_of_gaussW h₀).2.aestronglyMeasurable
      exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable.mul hHm.eNorm
    refine (lintegral_mono (g := fun z : HPlane =>
      ENNReal.ofReal (Real.exp (-(max c1 c2) * ‖z.2‖ ^ 2)) * ‖H z‖ₑ +
        ENNReal.ofReal (Real.exp (-(max c1 c2) * ‖z.2‖ ^ 2)) * ‖duhamel N z‖ₑ)
      fun z => ?_).trans_lt ?_
    · beta_reduce
      rw [← mul_add]
      exact mul_le_mul_right (eNorm_add_le _ _) _
    rw [lintegral_add_left' hm]
    exact ENNReal.add_lt_top.2
      ⟨(lintegral_mono fun z => mul_le_mul_left (hw c1 (le_max_left _ _) z) _).trans_lt k1,
        (lintegral_mono fun z => mul_le_mul_left (hw c2 (le_max_right _ _) z) _).trans_lt k2⟩
  exact h.unique hsum hg hgsum

end Magnetic
