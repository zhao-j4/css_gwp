module

public import css_gwp.Conclusion.Distributional.Defs
public import css_gwp.Conclusion.Distributional.HeatGauge.Defs
import css_gwp.Conclusion.Basic
import css_gwp.Conclusion.Distributional.Basic
import css_gwp.Conclusion.Distributional.GaugeEquation
import css_gwp.Conclusion.Distributional.GaugeTransform
import css_gwp.Conclusion.Limit.Pairings
import css_gwp.Caloric.Extension
import css_gwp.Caloric.Uniqueness
import css_gwp.Difference.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Unconditional uniqueness for the equations at `s = 0`

The gauge transformation to DeTurck gauge reduces the uniqueness of finite-energy solutions in
caloric-temporal gauge to Theorem 10.8.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- A gauge function in `L²` whose gradient vanishes is zero. -/
theorem ae_eq_of_dχ {g g' : Gauge} (h : MemLp g.χ 2 volume) (h' : MemLp g'.χ 2 volume)
    (hd : ∀ k, g.dχ k =ᵐ[volume] g'.dχ k) : g.χ =ᵐ[volume] g'.χ := by
  obtain ⟨c, hc⟩ := ae_const_of_weakGrad_zero (u := fun x => g.χ x - g'.χ x) fun j => by
    refine ((g.weak_d j).sub (g'.weak_d j)).congr_ae EventuallyEq.rfl ?_
    rw [Measure.restrict_univ]
    exact (hd j).mono fun x hx => by simp only [hx, sub_self]
  have h1 : MemLp (fun _ : Plane => c) 2 volume := (h.sub h').ae_eq hc
  have h2 : c = 0 := by
    rcases (memLp_const_iff (by norm_num)).1 h1 with h3 | h3
    · exact h3
    · simp at h3
  filter_upwards [hc] with x hx
  rw [h2] at hx
  exact sub_eq_zero.1 hx

/-- At time zero the gauge transformation to DeTurck gauge is trivial. -/
theorem IsHeatGauge.equiv_zero {T : ℝ} {h : ℝ → Plane → ℝ} {g : ℝ → Gauge}
    (hg : IsHeatGauge T h g) {X Y : FEConfig} (hY : IsGaugeTransform (g 0) X Y) : Y.Equiv X := by
  have hd : ∀ k, (g 0).dχ k =ᵐ[volume] fun _ => 0 := fun k => by
    have h1 : HasWeakDeriv univ (e k) (fun _ => (0 : ℝ)) ((g 0).dχ k) :=
      ((g 0).weak_d k).congr_ae (by rw [Measure.restrict_univ]; exact hg.init) EventuallyEq.rfl
    have h2 := h1.ae_unique isOpen_univ HasWeakDeriv.zero
    rwa [Measure.restrict_univ] at h2
  refine ⟨fun k => ?_, ?_⟩
  · filter_upwards [hY.a k, hd k] with x h1 h2
    rw [h1, h2, add_zero]
  · filter_upwards [hY.scalar, hg.init] with x h1 h2
    rw [h1, Gauge.phase, h2]
    simp

/-- **Unconditional uniqueness** for the equations at `s = 0`. The gauge transformation to DeTurck
gauge reduces it to Theorem 10.8. Two solutions with the same data are then gauge equivalent, so
they have the same electric field and the same electric potential, and `∂_tA_j = F_{tj} + ∂_jA_t`
shows that the magnetic potentials agree. -/
theorem IsReducedCT.unique {lam S T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {X X' : ℝ → FEConfig} (h : IsReducedCT lam S (Icc 0 T) X)
    (h' : IsReducedCT lam S (Icc 0 T) X') (h0 : (X 0).Equiv (X' 0)) :
    ∀ t ∈ Icc 0 T, (X t).Equiv (X' t) := by
  obtain ⟨g, hg⟩ := h.exists_isHeatGauge hT hS
  obtain ⟨g', hg'⟩ := h'.exists_isHeatGauge hT hS
  obtain ⟨Y, hY, hYX⟩ := h.exists_solutionDT hlam hT hS hg
  obtain ⟨Y', hY', hYX'⟩ := h'.exists_solutionDT hlam hT hS hg'
  have h00 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hu := unconditional_uniqueness hT.le hY hY'
    ((hg.equiv_zero (hYX 0 h00)).trans (h0.trans (hg'.equiv_zero (hYX' 0 h00)).symm))
  -- the electric fields and potentials agree
  have hE : ∀ t ∈ Icc 0 T, ∀ j, (X t).elecField j =ᵐ[volume] (X' t).elecField j := fun t ht j =>
    ((hYX t ht).elecField_ae j).symm.trans
      (((hu t ht).symm.isGaugeTransform.elecField_ae j).trans ((hYX' t ht).elecField_ae j))
  have hP : ∀ t ∈ Icc 0 T, (X t).elecPot S 0 = (X' t).elecPot S 0 := fun t ht =>
    heatDivPot_congr (hE t ht)
  -- so do the magnetic potentials
  have hcont : ∀ {Z : ℝ → FEConfig}, ContinuousOn Z (Icc 0 T) → ∀ j, ∀ ψ : Plane → ℝ,
      Continuous ψ → HasCompactSupport ψ →
      ContinuousOn (fun t => ∫ x, (Z t).a j x * ψ x) (Icc 0 T) := fun {Z} hZ j ψ hψ hc t ht => by
    refine tendsto_distE_integral_a ?_ hψ hc j
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 (hZ t ht)) (fun _ => zero_le) fun r => distE_le_edist _ _
  have ha : ∀ t ∈ Icc 0 T, ∀ j, (X t).a j =ᵐ[volume] (X' t).a j := by
    intro t ht j
    have hloc : ∀ Z : FEConfig, LocallyIntegrable (Z.a j) := fun Z =>
      (Z.memLp_a j).locallyIntegrable (by norm_num)
    refine ae_eq_of_integral_contDiff_smul_eq (hloc _) (hloc _) fun ψ hψ hc => ?_
    have hD : ∀ r ∈ Ioo 0 T, HasDerivAt
        (fun r => (∫ x, (X r).a j x * ψ x) - ∫ x, (X' r).a j x * ψ x) 0 r := fun r hr => by
      have hr' := Ioo_subset_Icc_self hr
      have hi : r ∈ interior (Icc 0 T) := by rwa [interior_Icc]
      have h1 := (h.ampere j ψ hψ hc r hi).sub (h'.ampere j ψ hψ hc r hi)
      rw [hP r hr', integral_congr_ae (g := fun x => (X' r).elecField j x * ψ x)
        ((hE r hr' j).mono fun x hx => by simp only [hx]), sub_self] at h1
      exact h1
    have hc1 := (hcont h.continuousOn j ψ hψ.continuous hc).sub
      (hcont h'.continuousOn j ψ hψ.continuous hc)
    have h2 : ((∫ x, (X t).a j x * ψ x) - ∫ x, (X' t).a j x * ψ x) =
        (∫ x, (X 0).a j x * ψ x) - ∫ x, (X' 0).a j x * ψ x := by
      rcases ht.1.eq_or_lt with h2 | h2
      · rw [← h2]
      · obtain ⟨c, -, hc2⟩ := exists_hasDerivAt_eq_slope _ (fun _ => (0 : ℝ)) h2
          (hc1.mono (Icc_subset_Icc_right ht.2)) fun r hr => hD r ⟨hr.1, hr.2.trans_le ht.2⟩
        rcases div_eq_zero_iff.1 hc2.symm with h3 | h3
        · exact sub_eq_zero.1 h3
        · linarith
    have h3 : (∫ x, (X 0).a j x * ψ x) = ∫ x, (X' 0).a j x * ψ x :=
      integral_congr_ae ((h0.1 j).mono fun x hx => by simp only [hx])
    rw [h3, sub_self] at h2
    simpa only [smul_eq_mul, mul_comm] using sub_eq_zero.1 h2
  -- hence the gauge functions, and the scalar fields
  intro t ht
  have hd : ∀ k, (g t).dχ k =ᵐ[volume] (g' t).dχ k := fun k => by
    filter_upwards [(hYX t ht).a k, (hYX' t ht).a k, (hu t ht).1 k, ha t ht k] with x h1 h2 h3 h4
    rw [h1, h2, h4] at h3
    exact add_left_cancel h3
  have hχ := ae_eq_of_dχ (hg.memLp t ht) (hg'.memLp t ht) hd
  refine ⟨ha t ht, ?_⟩
  filter_upwards [(hYX t ht).scalar, (hYX' t ht).scalar, (hu t ht).2, hχ] with x h1 h2 h3 h4
  rw [h1, h2, Gauge.phase, Gauge.phase, h4] at h3
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) h3

end Magnetic
