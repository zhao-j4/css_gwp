module

public import css_gwp.Strichartz.Defs
import css_gwp.Strichartz.Classical.Exponents
import css_gwp.Strichartz.Classical.Paths
import css_gwp.Strichartz.Classical.Duhamel
import css_gwp.Strichartz.Classical.Dual
import css_gwp.Strichartz.Classical.DualTest

/-!
# The classical Strichartz estimate on `[0, T] × ℝ²`

Section 8 of the paper, Lemma 8.3 (`lem:strichartz-classical`). The analytic input is the Strichartz
estimate for the Schrödinger group from the Tau Ceti library, in weak form. By Duhamel's formula it
gives the dual estimate for an `H^∞` path (`css_gwp.Strichartz.Classical.Dual`), which is then
tested on `‖u‖_q^{p-q} |u|^{q-2} u` (`css_gwp.Strichartz.Classical.DualTest`). The pair `(∞, 2)`
follows from Duhamel's formula and the unitarity of the group.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

public section

namespace Magnetic

/-- The source of Duhamel's formula has the `L¹_t L²_x` norm of `(i∂_t + Δ) u`. -/
private theorem classical_lintegral_src {T : ℝ} {u : HPlane → ℂ} (hT : 0 < T) (hu : HinfPath T u) :
    ∫⁻ t in Ioc 0 T, ‖classicalPath T (classicalSrc T u) t‖ₑ =
      ∫⁻ t in Ioo 0 T, eLpNorm (sl (paraOp 0 u) t) 2 volume := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [classicalPath_enorm hT (classicalSrc_hinfPath hT hu) (Ioo_subset_Icc_self ht)]
  exact congrArg (fun g => eLpNorm g 2 volume)
    (funext fun x => classicalSrc_eqOn hu ⟨ht, mem_univ x⟩)

/-- The pair `(∞, 2)`. -/
private theorem classical_strichartz_top {T : ℝ} {u : HPlane → ℂ} (hT : 0 < T)
    (hu : HinfPath T u) :
    mixedNorm (Ioo 0 T) ⊤ 2 u ≤ eLpNorm (sl u 0) 2 volume +
      ∫⁻ t in Ioo 0 T, eLpNorm (sl (paraOp 0 u) t) 2 volume := by
  rw [← classical_lintegral_src hT hu,
    ← classicalPath_enorm hT hu (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)]
  set v := classicalPath T u with hv
  set N := classicalPath T (classicalSrc T u) with hN
  set D := ‖v 0‖ₑ + ∫⁻ t in Ioc 0 T, ‖N t‖ₑ with hD
  have hb : ∀ t ∈ Ioo 0 T, eLpNorm (sl u t) 2 volume ≤ D := by
    intro t ht
    have htc := Ioo_subset_Icc_self ht
    have hS : ∀ (s : ℝ) (f : Lp ℂ 2 (volume : Measure Plane)),
        ‖TauCeti.schrodingerPropagator ℂ s f‖ₑ = ‖f‖ₑ := fun s f => by
      rw [TauCeti.schrodingerPropagator_def, TauCeti.enorm_phasePropagator_apply]
    have h := classical_duhamel hT hu htc
    rw [← hv, ← hN, intervalIntegral.integral_of_le htc.1] at h
    rw [← classicalPath_enorm hT hu htc, ← hv, h, hD]
    refine eNorm_sub_le.trans (add_le_add (hS _ _).le ?_)
    rw [eNorm_smul, show ‖Complex.I‖ₑ = 1 by rw [← ofReal_norm]; simp, one_mul]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simp only [hS]
    exact lintegral_mono_set (Ioc_subset_Ioc_right htc.2)
  unfold mixedNorm
  by_cases hm : AEStronglyMeasurable (fun t => eLpNorm (sl u t) 2 volume)
      (volume.restrict (Ioo 0 T))
  swap
  · have hc : ContinuousOn v (Ioo 0 T) :=
      (classicalPath_continuousOn hT hu).mono Ioo_subset_Icc_self
    refine absurd ?_ hm
    refine (hc.eNorm.aemeasurable measurableSet_Ioo).aestronglyMeasurable.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
    exact classicalPath_enorm hT hu (Ioo_subset_Icc_self ht)
  rw [eLpNorm_exponent_top hm]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun t ht => ?_))
  rw [eNorm_eq_self]
  exact hb t ht

/-- **Lemma 8.3** (`lem:strichartz-classical`), the Strichartz estimate for
`(i∂_t + Δ) u = N` on `[0, T] × ℝ²`. The constant does not depend on `T`. -/
theorem classical_strichartz {p q : ℝ≥0∞} (hpq : IsAdmissible p q) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (u : HPlane → ℂ), 0 < T → HinfPath T u →
      mixedNorm (Ioo 0 T) p q u ≤ C * (eLpNorm (sl u 0) 2 volume +
        ∫⁻ t in Ioo 0 T, eLpNorm (sl (paraOp 0 u) t) 2 volume) := by
  have hscale := classical_admissible_scaling hpq
  by_cases hp : p = ⊤
  · have hq : q = 2 := by
      have h1 := hpq.scaling
      rw [hp, ENNReal.div_top, zero_add] at h1
      have hq0 : q ≠ 0 := (zero_lt_two.trans_le hpq.two_le_right).ne'
      have hqt : q ≠ ⊤ := by
        intro h
        rw [h, ENNReal.div_top] at h1
        exact zero_ne_one h1
      exact ((ENNReal.div_eq_one_iff hq0 hqt).1 h1).symm
    subst hp hq
    refine ⟨1, fun T u hT hu => ?_⟩
    rw [ENNReal.coe_one, one_mul]
    exact classical_strichartz_top hT hu
  -- finite time exponent: `2 < p < ∞` and `2 < q < ∞`
  set a := p.toReal with ha
  set b := q.toReal with hb
  have hpa : p = ENNReal.ofReal a := (ENNReal.ofReal_toReal hp).symm
  have ha2 : 2 < a := by
    have h2 : (2 : ℝ≥0∞) < p :=
      lt_of_le_of_ne hpq.two_le_left (classical_admissible_ne_two hpq).symm
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp).2 h2
  have ha0 : 0 < a := by linarith
  rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ← ha, ← hb] at hscale
  have hainv : a⁻¹ < 2⁻¹ := inv_strictAnti₀ two_pos ha2
  have hbinv : 0 < b⁻¹ := by linarith
  have hb0 : 0 < b := inv_pos.1 hbinv
  have hq : q ≠ ⊤ := fun h => by
    rw [hb, h, ENNReal.toReal_top] at hb0
    exact lt_irrefl _ hb0
  have hqb : q = ENNReal.ofReal b := (ENNReal.ofReal_toReal hq).symm
  have hb2 : 2 ≤ b := by
    simpa using ENNReal.toReal_mono hq hpq.two_le_right
  have hb1 : 1 < b := by linarith
  have ha1 : 1 < a := by linarith
  have hHa : (a / (a - 1)).toNNReal.HolderConjugate a.toNNReal :=
    (Real.HolderConjugate.conjExponent ha1).symm.toNNReal
  have hHb : (ENNReal.ofReal (b / (b - 1))).HolderConjugate (ENNReal.ofReal b) :=
    (Real.HolderConjugate.conjExponent hb1).symm.ennrealOfReal
  have hq2 : (2 : ℝ≥0) < a.toNNReal := by
    rw [Real.lt_toNNReal_iff_coe_lt]
    exact ha2
  obtain ⟨C, hC⟩ := classicalDual_bound (p := (a / (a - 1)).toNNReal) (q := a.toNNReal)
    (r := ENNReal.ofReal b) (r' := ENNReal.ofReal (b / (b - 1))) hq2 hHa (by
      rw [Real.coe_toNNReal _ ha0.le, ENNReal.toReal_inv, ENNReal.toReal_ofReal hb0.le,
        div_eq_mul_inv]
      exact hscale)
  refine ⟨C, fun T u hT hu => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hsrc := classicalSrc_hinfPath hT hu
  rw [← classical_lintegral_src hT hu, ← classicalPath_enorm hT hu h0, hpa, hqb]
  refine classicalDual_test hT hu ha2 hb2 C _ fun G M hG hM hG0 hW => ?_
  exact hC T (classicalPath T u 0) (classicalPath T (classicalSrc T u)) (classicalPath T u)
    hT.le (classicalPath_integrable hT hsrc) (fun t ht => classical_duhamel hT hu ht)
    G M hG hM hG0 hW

end Magnetic
