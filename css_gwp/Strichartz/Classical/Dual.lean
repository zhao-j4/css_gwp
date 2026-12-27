module

public import TauCeti.Analysis.PDE.Schrodinger.Strichartz
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The dual form of the Strichartz estimate for Duhamel's formula on the plane

Section 8 of the paper, Lemma 8.3. Let `S(t)` be the Schrödinger group on `L²(ℝ²)` and
`v(t) = S(t) v₀ - i ∫_0^t S(t - r) N(r) dr` on `[0, T]`. Then for bounded `G : ℝ → L²` supported
in `[0, T]`,
`|∫ ⟪v(t), G(t)⟫ dt| ≤ C (‖v₀‖₂ + ∫_0^T ‖N‖₂) ‖G‖_{L^{p'}_t L^{q'}_x}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

public section

namespace Magnetic

local notation "X₂" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))

/-- The Schrödinger group is jointly continuous in time and datum. -/
theorem classicalDual_continuous_propagator :
    Continuous fun z : ℝ × X₂ => TauCeti.schrodingerPropagator ℂ z.1 z.2 := by
  have h : Continuous fun z : X₂ × ℝ => TauCeti.schrodingerPropagator ℂ z.2 z.1 := by
    refine continuous_prod_of_continuous_lipschitzWith
      (fun z : X₂ × ℝ => TauCeti.schrodingerPropagator ℂ z.2 z.1) 1 (fun f => ?_) (fun t => ?_)
    · simp only [TauCeti.schrodingerPropagator_def]
      exact TauCeti.continuous_phasePropagator_apply _ f
    · refine LipschitzWith.of_dist_le_mul fun f g => ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, TauCeti.schrodingerPropagator_def,
        TauCeti.norm_phasePropagator_apply, NNReal.coe_one, one_mul]
  exact h.comp continuous_swap

/-- The Schrödinger group preserves the `L²` norm. -/
private theorem classicalDual_enorm (t : ℝ) (f : X₂) :
    ‖TauCeti.schrodingerPropagator ℂ t f‖ₑ = ‖f‖ₑ := by
  rw [TauCeti.schrodingerPropagator_def, TauCeti.enorm_phasePropagator_apply]

private theorem classicalDual_norm (t : ℝ) (f : X₂) :
    ‖TauCeti.schrodingerPropagator ℂ t f‖ = ‖f‖ := by
  rw [TauCeti.schrodingerPropagator_def, TauCeti.norm_phasePropagator_apply]

/-- A bounded `G` supported in `[0, T]` is integrable. -/
private theorem classicalDual_integrable {T M : ℝ} {G : ℝ → X₂} (hG : AEStronglyMeasurable G)
    (hM : ∀ t, ‖G t‖ ≤ M) (h0 : ∀ t ∉ Icc 0 T, G t = 0) : Integrable G := by
  have h : (Icc 0 T).indicator G = G :=
    indicator_eq_self.2 fun t ht => by_contra fun hc => ht (h0 t hc)
  rw [← h, integrable_indicator_iff measurableSet_Icc]
  exact IntegrableOn.of_bound measure_Icc_lt_top hG.restrict M (Eventually.of_forall hM)

private theorem classicalDual_integrable_propagator {G : ℝ → X₂} (hG : Integrable G) :
    Integrable fun t => TauCeti.schrodingerPropagator ℂ (-t) (G t) := by
  refine hG.norm.mono' ?_ (Eventually.of_forall fun t => (classicalDual_norm _ _).le)
  exact classicalDual_continuous_propagator.comp_aestronglyMeasurable
    (continuous_neg.aestronglyMeasurable.prodMk hG.aestronglyMeasurable)

/-- The dual Strichartz estimate for Duhamel's formula, at a non-endpoint admissible pair with
time exponent `q` (and `p` its conjugate) and space exponent `r` (and `r'` its conjugate). -/
theorem classicalDual_bound {p q : ℝ≥0} {r r' : ℝ≥0∞} [r'.HolderConjugate r] (hq : 2 < q)
    (hpq : p.HolderConjugate q) (hqr : 2 / (q : ℝ) + 2 * (r⁻¹).toReal = 1) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (v₀ : X₂) (N v : ℝ → X₂), 0 ≤ T → Integrable N →
      (∀ t ∈ Icc 0 T, v t = TauCeti.schrodingerPropagator ℂ t v₀ -
        Complex.I • ∫ s in (0 : ℝ)..t, TauCeti.schrodingerPropagator ℂ (t - s) (N s)) →
      ∀ (G : ℝ → X₂) (M : ℝ), AEStronglyMeasurable G → (∀ t, ‖G t‖ ≤ M) →
        (∀ t ∉ Icc 0 T, G t = 0) →
        AEStronglyMeasurable (fun t => eLpNorm (G t) r' volume) →
        ‖∫ t, ⟪v t, G t⟫_ℂ‖ₑ ≤ C * (‖v₀‖ₑ + ∫⁻ s in Ioc 0 T, ‖N s‖ₑ) *
          eLpNorm (fun t => eLpNorm (G t) r' volume) p volume := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨C, hC⟩ := TauCeti.exists_enorm_integral_inner_schrodingerPropagator_le
    (E := EuclideanSpace ℝ (Fin 2)) (p := p) (q := q) (r := r) (r' := r') hq hpq
    (by rw [hdim]; simpa using hqr)
  refine ⟨C, fun T v₀ N v hT hN hv G M hG hM h0 hW' => ?_⟩
  set S : ℝ → X₂ →L[ℂ] X₂ := fun t => TauCeti.schrodingerPropagator ℂ t with hS
  have hScont : Continuous fun z : ℝ × X₂ => S z.1 z.2 := classicalDual_continuous_propagator
  have hadd : ∀ (a b : ℝ) (f : X₂), S (a + b) f = S a (S b f) := fun a b f => by
    simp only [hS, TauCeti.schrodingerPropagator_def]
    exact TauCeti.phasePropagator_add_apply _ a b f
  have hGi : Integrable G := classicalDual_integrable hG hM h0
  set W := eLpNorm (fun t => eLpNorm (G t) r' volume) p volume with hW
  -- the kernel of the Duhamel term
  set U : Set (ℝ × ℝ) := {z | z.2 ∈ Ioc 0 T ∧ z.2 < z.1} with hU
  set K : ℝ × ℝ → ℂ := U.indicator fun z => ⟪S (z.1 - z.2) (N z.2), G z.1⟫_ℂ with hK
  have hUm : MeasurableSet U :=
    (measurable_snd measurableSet_Ioc).inter (measurableSet_lt measurable_snd measurable_fst)
  have hKint : Integrable K (volume.prod volume) := by
    refine (hGi.norm.mul_prod hN.norm).mono' (AEStronglyMeasurable.indicator ?_ hUm)
      (Eventually.of_forall fun z => ?_)
    · refine AEStronglyMeasurable.inner ?_ hG.comp_fst
      exact hScont.comp_aestronglyMeasurable
        ((continuous_fst.sub continuous_snd).aestronglyMeasurable.prodMk
          hN.aestronglyMeasurable.comp_snd)
    · refine (norm_indicator_le_norm_self _ _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [classicalDual_norm, mul_comm]
  have hfree : Integrable fun t => ⟪S t v₀, G t⟫_ℂ := by
    refine (hGi.norm.const_mul ‖v₀‖).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (hScont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.inner hG
    · exact (norm_inner_le_norm _ _).trans_eq (by rw [classicalDual_norm])
  have hsplit : ∀ t, ⟪v t, G t⟫_ℂ = ⟪S t v₀, G t⟫_ℂ + Complex.I * ∫ s, K (t, s) := by
    intro t
    by_cases ht : t ∈ Icc 0 T
    swap
    · have : (fun s => K (t, s)) = 0 := by
        funext s
        simp [hK, indicator_apply, h0 t ht]
      simp [this, h0 t ht]
    have hKt : (fun s => K (t, s)) =
        (Ioo 0 t).indicator fun s => ⟪S (t - s) (N s), G t⟫_ℂ := by
      funext s
      have : (t, s) ∈ U ↔ s ∈ Ioo 0 t :=
        ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans ht.2⟩, h.2⟩⟩
      simp only [hK, indicator_apply, this]
    have hint : Integrable (fun s => S (t - s) (N s)) (volume.restrict (Ioc 0 t)) := by
      refine hN.norm.restrict.mono' ?_ (Eventually.of_forall fun s => (classicalDual_norm _ _).le)
      exact hScont.comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
          hN.aestronglyMeasurable.restrict)
    have hin : ⟪∫ s in Ioc 0 t, S (t - s) (N s), G t⟫_ℂ =
        ∫ s in Ioc 0 t, ⟪S (t - s) (N s), G t⟫_ℂ := by
      rw [← inner_conj_symm, ← integral_inner hint, ← integral_conj]
      simp only [inner_conj_symm]
    rw [hv t ht, intervalIntegral.integral_of_le ht.1, inner_sub_left, inner_smul_left, hKt,
      integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, ← hin,
      Complex.conj_I]
    ring
  have hKl : Integrable fun t => ∫ s, K (t, s) := hKint.integral_prod_left
  have hfreeb : ‖∫ t, ⟪S t v₀, G t⟫_ℂ‖ₑ ≤ C * ‖v₀‖ₑ * W :=
    hC v₀ G hG (classicalDual_integrable_propagator hGi)
  have hduh : ‖∫ t, ∫ s, K (t, s)‖ₑ ≤ C * (∫⁻ s in Ioc 0 T, ‖N s‖ₑ) * W := by
    rw [integral_integral_swap (f := fun t s => K (t, s)) hKint]
    have hb : ∀ s, ‖∫ t, K (t, s)‖ₑ ≤
        (Ioc 0 T).indicator (fun s => C * ‖N s‖ₑ * W) s := by
      intro s
      by_cases hs : s ∈ Ioc 0 T
      swap
      · have : (fun t => K (t, s)) = 0 := by
          funext t
          have : (t, s) ∉ U := fun h => hs h.1
          simp [hK, this]
        simp [this]
      rw [indicator_of_mem hs]
      set G' : ℝ → X₂ := (Ioi s).indicator G with hG'
      have hG'm : AEStronglyMeasurable G' := hG.indicator measurableSet_Ioi
      have hG'i : Integrable G' := hGi.indicator measurableSet_Ioi
      have he : (fun t => K (t, s)) = fun t => ⟪S t (S (-s) (N s)), G' t⟫_ℂ := by
        funext t
        have : (t, s) ∈ U ↔ t ∈ Ioi s := ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
        rw [← hadd, ← sub_eq_add_neg]
        by_cases h : t ∈ Ioi s
        · rw [hG', indicator_of_mem h, hK, indicator_of_mem (this.2 h)]
        · rw [hG', indicator_of_notMem h, hK, indicator_of_notMem (mt this.1 h), inner_zero_right]
      rw [he]
      refine (hC (S (-s) (N s)) G' hG'm (classicalDual_integrable_propagator hG'i)).trans ?_
      rw [classicalDual_enorm]
      have he' : (fun t => eLpNorm (G' t) r' volume) =
          (Ioi s).indicator fun t => eLpNorm (G t) r' volume := by
        funext t
        by_cases h : t ∈ Ioi s
        · rw [hG', indicator_of_mem h, indicator_of_mem h]
        · rw [hG', indicator_of_notMem h, indicator_of_notMem h,
            eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
      refine mul_le_mul_right (eLpNorm_mono_eNorm ?_ fun t => ?_) _
      · rw [he']
        exact hW'.indicator measurableSet_Ioi
      · rw [eNorm_eq_self, eNorm_eq_self, congrFun he' t]
        exact indicator_le_self _ _ t
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hb).trans_eq ?_)
    rw [lintegral_indicator measurableSet_Ioc,
      lintegral_mul_const'' _ (hN.aestronglyMeasurable.eNorm.const_mul _).restrict,
      lintegral_const_mul'' _ hN.aestronglyMeasurable.eNorm.restrict]
  rw [integral_congr_ae (Eventually.of_forall hsplit), integral_add hfree (hKl.const_mul _),
    integral_const_mul]
  refine (eNorm_add_le _ _).trans ?_
  rw [eNorm_mul, show ‖Complex.I‖ₑ = 1 by rw [← ofReal_norm]; simp, one_mul, mul_add, add_mul]
  exact add_le_add hfreeb hduh

end Magnetic
