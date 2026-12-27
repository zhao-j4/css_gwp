module

public import css_gwp.Magnetic.LinearDefs
import css_gwp.Magnetic.BiotSavart.Convolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import css_gwp.Caloric.Existence.Tools
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Section 7: `∇Δ⁻¹ : L¹ ∩ L² → L⁴`

The Biot–Savart kernel is split into the part in the unit disc, which is in `L^{4/3}`, and the
part outside, which is in `L⁴`. Young's inequality with constant one then gives
`‖∇Δ⁻¹ f‖_{L⁴} ≲ ‖f‖_{L¹} + ‖f‖_{L²}`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- Young's inequality for `[0, ∞]`-valued functions, in terms of `L^p` norms, with value in
`L⁴`. -/
private lemma eLpNorm_four_young_le {K F : Plane → ℝ≥0∞} (hK : Measurable K)
    (hF : AEMeasurable F) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hq1 : 1 ≤ q)
    (hq : q ≠ ⊤) (h : (4 : ℝ)⁻¹ = p.toReal⁻¹ + q.toReal⁻¹ - 1)
    (hKf : eLpNorm K p volume ≠ ⊤) (hFf : eLpNorm F q volume ≠ ⊤) :
    eLpNorm (fun x => ∫⁻ y, K (x - y) * F y) 4 volume ≤
      eLpNorm K p volume * eLpNorm F q volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hσ : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq hq1
  have hσ0 : 0 < p.toReal := one_pos.trans_le hσ
  have hr0 : 0 < q.toReal := one_pos.trans_le hr
  rw [Existence.eLpNorm_ennreal hK.aemeasurable hp0 hp] at hKf ⊢
  rw [Existence.eLpNorm_ennreal hF hq0 hq] at hFf ⊢
  have hA : ∫⁻ x, K x ^ p.toReal ≠ ⊤ := fun e => hKf (by
    rw [e, ENNReal.top_rpow_of_pos (by positivity)])
  have hB : ∫⁻ x, F x ^ q.toReal ≠ ⊤ := fun e => hFf (by
    rw [e, ENNReal.top_rpow_of_pos (by positivity)])
  have hconv : AEMeasurable (fun x => ∫⁻ y, K (x - y) * F y) := by
    have : AEMeasurable (fun z : Plane × Plane => K (z.1 - z.2) * F z.2)
        (volume.prod volume) :=
      (hK.comp measurable_sub).aemeasurable.mul hF.comp_snd
    exact this.lintegral_prod_right'
  have hY := lintegral_young_le hK hF hσ hr (by norm_num : (0 : ℝ) < 4) h hA hB
  rw [Existence.eLpNorm_ennreal hconv (by norm_num) ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow hY (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 2 <;> ring

/-- `1_{|x| ≤ 1} |x|^{-4/3}` is integrable on `ℝ²`. -/
private lemma integrable_indicator_rpow :
    Integrable fun x : Plane => (Iic (1 : ℝ)).indicator (fun r => r ^ (-(4 / 3) : ℝ)) ‖x‖ := by
  refine (integrable_fun_norm_addHaar (volume : Measure Plane)
    (f := (Iic (1 : ℝ)).indicator fun r => r ^ (-(4 / 3) : ℝ))).2 ?_
  have hd : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  simp only [hd, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun r : ℝ => r ^ (-(1 / 3) : ℝ)) (Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := -(1 / 3)) (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
    refine hi.congr_fun (fun r hr => ?_) measurableSet_Ioc
    rw [indicator_of_mem (show r ∈ Iic (1 : ℝ) from hr.2)]
    conv_rhs => arg 1; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr.1]
    norm_num
  · refine (integrableOn_zero (μ := volume) (s := Ioi (1 : ℝ))).congr_fun (fun r hr => ?_)
      measurableSet_Ioi
    rw [indicator_of_notMem (show r ∉ Iic (1 : ℝ) from not_le.2 hr), mul_zero]

/-- The part of the Biot–Savart kernel in the unit disc. -/
private noncomputable def nearK (k : Fin 2) : Plane → ℝ :=
  (closedBall (0 : Plane) 1).indicator (newtonGrad k)

/-- The part of the Biot–Savart kernel outside the unit disc. -/
private noncomputable def farK (k : Fin 2) : Plane → ℝ :=
  (closedBall (0 : Plane) 1)ᶜ.indicator (newtonGrad k)

private lemma nearK_add_farK (k : Fin 2) (z : Plane) : nearK k z + farK k z = newtonGrad k z :=
  indicator_self_add_compl_apply _ _ z

private lemma measurable_nearK (k : Fin 2) : Measurable (nearK k) :=
  (measurable_newtonGrad k).indicator isClosed_closedBall.measurableSet

private lemma measurable_farK (k : Fin 2) : Measurable (farK k) :=
  (measurable_newtonGrad k).indicator isClosed_closedBall.measurableSet.compl

private lemma eLpNorm_nearK_ne_top (k : Fin 2) :
    eLpNorm (fun x => ‖nearK k x‖ₑ) (4 / 3) volume ≠ ⊤ := by
  have hm : AEStronglyMeasurable (nearK k) volume :=
    (measurable_nearK k).aestronglyMeasurable
  rw [eLpNorm_eNorm _ hm]
  have h43 : (4 / 3 : ℝ≥0∞).toReal = 4 / 3 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  have h0 : (4 / 3 : ℝ≥0∞) ≠ 0 := by simp
  have ht : (4 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  refine ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top h0 ht hm).2 ?_).ne
  rw [h43]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
    (hasFiniteIntegral_iff_eNorm.1 integrable_indicator_rpow.hasFiniteIntegral)
  by_cases hx : x ∈ closedBall (0 : Plane) 1
  · have hx1 : ‖x‖ ∈ Iic (1 : ℝ) := by simpa using hx
    have hb : ‖nearK k x‖ ≤ ‖x‖⁻¹ := by
      rw [nearK, indicator_of_mem hx, Real.norm_eq_abs]
      refine (abs_newtonGrad_le k x).trans (mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _)) ?_)
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    rw [indicator_of_mem hx1, Real.rpow_neg (norm_nonneg _),
      ← Real.inv_rpow (norm_nonneg _), ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (Real.rpow_le_rpow (norm_nonneg _) hb (by norm_num)).trans (le_abs_self _)
  · rw [nearK, indicator_of_notMem hx, eNorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le

private lemma eLpNorm_farK_ne_top (k : Fin 2) :
    eLpNorm (fun x => ‖farK k x‖ₑ) 4 volume ≠ ⊤ := by
  have hm : AEStronglyMeasurable (farK k) volume := (measurable_farK k).aestronglyMeasurable
  rw [eLpNorm_eNorm _ hm]
  refine ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
    hm).2 ?_).ne
  rw [ENNReal.toReal_ofNat]
  have hfin : ∫⁻ x : Plane, ENNReal.ofReal ((1 + ‖x‖) ^ (-4 : ℝ)) < ⊤ :=
    finite_integral_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin
  by_cases hx : x ∈ closedBall (0 : Plane) 1
  · rw [farK, indicator_of_notMem (Set.notMem_compl_iff.2 hx), eNorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  have hx1 : 1 < ‖x‖ := by simpa using hx
  have hbd : ‖farK k x‖ ≤ (1 + ‖x‖)⁻¹ := by
    rw [farK, indicator_of_mem (by exact hx), Real.norm_eq_abs]
    refine (abs_newtonGrad_le k x).trans ?_
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    nlinarith only [Real.two_le_pi, hx1]
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  exact Real.rpow_le_rpow (norm_nonneg _) hbd (by norm_num)

/-- `‖∇Δ⁻¹f‖_{L⁴} ≲ ‖f‖_{L¹} + ‖f‖_{L²}`. -/
theorem gradInvLap_L4 : ∃ K : ℝ≥0, ∀ (f : Plane → ℝ) (k : Fin 2), MemLp f 1 volume →
    MemLp f 2 volume →
    eLpNorm (gradInvLap k f) 4 volume ≤ K * (eLpNorm f 1 volume + eLpNorm f 2 volume) := by
  set c : Fin 2 → ℝ≥0∞ := fun k => eLpNorm (fun x => ‖nearK k x‖ₑ) (4 / 3) volume +
    eLpNorm (fun x => ‖farK k x‖ₑ) 4 volume with hc
  have hct : ∑ k, c k ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ =>
    ENNReal.add_ne_top.2 ⟨eLpNorm_nearK_ne_top k, eLpNorm_farK_ne_top k⟩
  refine ⟨(∑ k, c k).toNNReal, fun f k h1 h2 => ?_⟩
  rw [ENNReal.coe_toNNReal hct]
  set F : Plane → ℝ≥0∞ := fun x => ‖f x‖ₑ with hFdef
  have hF : AEMeasurable F := h1.aestronglyMeasurable.eNorm
  have hF1 : eLpNorm F 1 volume = eLpNorm f 1 volume := eLpNorm_eNorm _ h1.aestronglyMeasurable
  have hF2 : eLpNorm F 2 volume = eLpNorm f 2 volume := eLpNorm_eNorm _ h1.aestronglyMeasurable
  have hN : Measurable fun x => ‖nearK k x‖ₑ := (measurable_nearK k).eNorm
  have hG : Measurable fun x => ‖farK k x‖ₑ := (measurable_farK k).eNorm
  set U : Plane → ℝ≥0∞ := fun x => ∫⁻ y, ‖nearK k (x - y)‖ₑ * F y with hU
  set V : Plane → ℝ≥0∞ := fun x => ∫⁻ y, ‖farK k (x - y)‖ₑ * F y with hV
  have hUm : AEMeasurable U := by
    have : AEMeasurable (fun z : Plane × Plane => ‖nearK k (z.1 - z.2)‖ₑ * F z.2)
        (volume.prod volume) := (hN.comp measurable_sub).aemeasurable.mul hF.comp_snd
    exact this.lintegral_prod_right'
  have hgrad : AEStronglyMeasurable (gradInvLap k f) volume := by
    have : AEStronglyMeasurable (fun z : Plane × Plane => newtonGrad k (z.1 - z.2) * f z.2)
        (volume.prod volume) :=
      ((measurable_newtonGrad k).comp measurable_sub).aestronglyMeasurable.mul
        h1.aestronglyMeasurable.comp_snd
    exact this.integral_prod_right'
  have hpt : ∀ x, ‖gradInvLap k f x‖ₑ ≤ ‖(U + V) x‖ₑ := by
    intro x
    rw [eNorm_eq_self, Pi.add_apply, hU, hV]
    simp only
    have hNx : AEMeasurable (fun y => ‖nearK k (x - y)‖ₑ * F y) :=
      (hN.comp (measurable_id.const_sub x)).aemeasurable.mul hF
    rw [← lintegral_add_left' hNx]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
    rw [eNorm_mul, ← add_mul, ← nearK_add_farK]
    exact mul_le_mul_left (eNorm_add_le _ _) _
  have hUb : eLpNorm U 4 volume ≤
      eLpNorm (fun x => ‖nearK k x‖ₑ) (4 / 3) volume * eLpNorm f 2 volume := by
    rw [← hF2]
    refine eLpNorm_four_young_le hN hF ?_ (ENNReal.div_ne_top (by simp) (by simp)) one_le_two
      ENNReal.ofNat_ne_top ?_ (eLpNorm_nearK_ne_top k) (by rw [hF2]; exact h2.eLpNorm_ne_top)
    · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      norm_num
    · rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
      norm_num
  have hVb : eLpNorm V 4 volume ≤
      eLpNorm (fun x => ‖farK k x‖ₑ) 4 volume * eLpNorm f 1 volume := by
    rw [← hF1]
    refine eLpNorm_four_young_le hG hF (by norm_num) ENNReal.ofNat_ne_top le_rfl
      ENNReal.one_ne_top ?_ (eLpNorm_farK_ne_top k) (by rw [hF1]; exact h1.eLpNorm_ne_top)
    rw [ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num
  refine (eLpNorm_mono_eNorm hgrad hpt).trans ?_
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  refine (add_le_add hUb hVb).trans ?_
  have hk : c k ≤ ∑ j, c j := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)
  rw [mul_add, add_comm (_ * eLpNorm f 1 volume)]
  exact add_le_add (mul_le_mul_left (le_self_add.trans hk) _)
    (mul_le_mul_left (le_add_self.trans hk) _)

end Magnetic
