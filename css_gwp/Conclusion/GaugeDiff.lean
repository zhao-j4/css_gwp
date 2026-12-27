module

public import css_gwp.Conclusion.Defs
public import css_gwp.Conclusion.GaugeDiff.Sobolev
public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.CoulombGauge
import css_gwp.Caloric.GeneralMetric.Approx
import css_gwp.Caloric.TraceMap.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import css_gwp.Caloric.GeneralRegularisation

/-!
# Stability of the metric under gauge transformations (Section 11)

`gauge_diff` is Lemma 11.3: the metric `dist_𝔈` is stable under gauge transformations which are
close in `H²`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- Multiplication by a function of modulus at most one does not increase `L^p` norms. -/
private theorem gaugeAux_eLpNorm_unit {c h : Plane → ℂ} (hc : AEStronglyMeasurable c volume)
    (hb : ∀ x, ‖c x‖ ≤ 1) (p : ℝ≥0∞) :
    eLpNorm (fun x => c x * h x) p volume ≤ eLpNorm h p volume := by
  by_cases hh : AEStronglyMeasurable h volume
  · refine eLpNorm_mono (hc.mul hh) fun x => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  · rw [eLpNorm_of_not_aestronglyMeasurable hh]
    exact le_top

/-- The difference of two phases is controlled by the sup norm of the difference of the gauge
functions, as a multiplier on `L^p`. -/
private theorem gaugeAux_eLpNorm_phase_sub (g g' : Gauge) (h : Plane → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun x => (g.phase x - g'.phase x) * h x) p volume ≤
      eLpNorm (fun x => g.χ x - g'.χ x) ⊤ volume * eLpNorm h p volume := by
  have hc : AEStronglyMeasurable (fun x => g.phase x - g'.phase x) volume :=
    g.aestronglyMeasurable_phase.sub g'.aestronglyMeasurable_phase
  refine (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hc).trans
    (mul_le_mul_left (eLpNorm_mono hc fun x => ?_) _)
  have e1 : g.phase x - g'.phase x =
      g'.phase x * (Complex.exp (Complex.I * ((g.χ x - g'.χ x : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one]
    unfold Gauge.phase
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e1, norm_mul, g'.norm_phase, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The part of `φ` where `|φ| > 2` is in `L²`, and the rest is bounded. -/
private theorem gaugeAux_split (Z : FEConfig) : ∃ g : Plane → ℂ,
    AEStronglyMeasurable g volume ∧
    eLpNorm g 2 volume ≤ eLpNorm (fun x => 1 - ‖Z.φ x‖ ^ 2) 2 volume ∧
    AEStronglyMeasurable (fun x => Z.φ x - g x) volume ∧ ∀ x, ‖Z.φ x - g x‖ ≤ 2 := by
  have hm : AEStronglyMeasurable Z.φ volume := by
    obtain ⟨-, hW⟩ := Z.weak_Dφ 0
    exact (locallyIntegrableOn_univ.1 hW.1).aestronglyMeasurable
  set g : Plane → ℂ := fun x => if 2 < ‖Z.φ x‖ then Z.φ x else 0 with hg
  have hgm : AEStronglyMeasurable g volume := by
    have h2 : Measurable fun z : ℂ => if 2 < ‖z‖ then z else 0 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_norm) measurable_id
        measurable_const
    exact (h2.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
  refine ⟨g, hgm, ?_, hm.sub hgm, fun x => ?_⟩
  · refine eLpNorm_mono hgm fun x => ?_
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

/-- **Lemma 11.3** (`lem:gauge-diff`), stability of the metric under gauge transformations
in `H²`. -/
theorem gauge_diff {lam : ℝ} (hlam : 0 < lam) : ∃ C : ℝ≥0, ∀ (X X' Y Y' : FEConfig) (g g' : Gauge),
    IsGaugeTransform g X Y → IsGaugeTransform g' X' Y' →
    MemLp g.χ 2 volume → MemLp g'.χ 2 volume → (∀ k, MemLp (g.dχ k) 2 volume) →
    (∀ k, MemLp (g'.dχ k) 2 volume) →
    distE Y Y' ≤ C * (distE X X' +
      (1 + X.higgsEnergy lam + X'.higgsEnergy lam) ^ (1 / 2 : ℝ) *
        (eLpNorm (fun x => g.χ x - g'.χ x) 2 volume +
          ∑ k, eLpNorm (fun x => g.dχ k x - g'.dχ k x) 2 volume +
          ∑ j, ∑ k, eLpNorm (fun x => g.ddχ j k x - g'.ddχ j k x) 2 volume)) := by
  obtain ⟨Cs, hCs⟩ := Gauge.exists_hTwoDiff_bounds
  set M : ℝ≥0 := NNReal.sqrt (Real.toNNReal (8 / lam)) + 2 with hM
  refine ⟨1 + (Cs * (4 + M) + 2 * Cs + 1), fun X X' Y Y' g g' hg hg' h2 h2' hd hd' => ?_⟩
  set N := g.hTwoDiff g' with hN
  change distE Y Y' ≤ _ * (distE X X' +
    (1 + X.higgsEnergy lam + X'.higgsEnergy lam) ^ (1 / 2 : ℝ) * N)
  set K : ℝ≥0∞ := (1 + X.higgsEnergy lam + X'.higgsEnergy lam) ^ (1 / 2 : ℝ) with hK
  have hK2 : K ^ 2 = 1 + X.higgsEnergy lam + X'.higgsEnergy lam := by
    rw [hK, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hK1 : 1 ≤ K := by
    refine ENNReal.one_le_rpow ?_ (by norm_num)
    exact le_self_add.trans le_self_add
  obtain ⟨hS, h4⟩ := hCs g g' h2 h2' hd hd'
  set S := eLpNorm (fun x => g.χ x - g'.χ x) ⊤ volume with hSdef
  obtain ⟨hda, -, hG, hdG, hDφ⟩ := hg.fields
  obtain ⟨hda', -, hG', hdG', hDφ'⟩ := hg'.fields
  -- the energy bounds
  have hE : X'.higgsEnergy lam ≤ K ^ 2 := hK2 ▸ le_add_self
  have h2E : ∑ j, eLpNorm (X'.Dφ j) 2 volume ^ 2 + eLpNorm X'.F 2 volume ^ 2 +
      ENNReal.ofReal (lam / 4) * eLpNorm (fun x => 1 - ‖X'.φ x‖ ^ 2) 2 volume ^ 2 ≤
      2 * K ^ 2 := by
    have := mul_le_mul_right hE 2
    rwa [FEConfig.higgsEnergy, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top] at this
  have hDb : ∀ j, eLpNorm (X'.Dφ j) 2 volume ≤ 2 * K := by
    intro j
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    have h1 : eLpNorm (X'.Dφ j) 2 volume ^ 2 ≤ 2 * K ^ 2 :=
      (Finset.single_le_sum (f := fun j => eLpNorm (X'.Dφ j) 2 volume ^ 2) (fun _ _ => zero_le)
        (Finset.mem_univ j)).trans ((le_self_add.trans le_self_add).trans h2E)
    refine h1.trans ?_
    rw [mul_pow]
    exact mul_le_mul_left (by norm_num) _
  have hchg : eLpNorm (fun x => 1 - ‖X'.φ x‖ ^ 2) 2 volume ≤
      (NNReal.sqrt (Real.toNNReal (8 / lam)) : ℝ≥0∞) * K := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    set a := eLpNorm (fun x => 1 - ‖X'.φ x‖ ^ 2) 2 volume with ha
    have h1 : ENNReal.ofReal (lam / 4) * a ^ 2 ≤ 2 * K ^ 2 := le_add_self.trans h2E
    have h8 : ENNReal.ofReal (4 / lam) * ENNReal.ofReal (lam / 4) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), show 4 / lam * (lam / 4) = 1 by field_simp,
        ENNReal.ofReal_one]
    have h9 : ENNReal.ofReal (4 / lam) * 2 = ENNReal.ofReal (8 / lam) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    have h2 := mul_le_mul_right h1 (ENNReal.ofReal (4 / lam))
    rw [← mul_assoc, h8, one_mul, ← mul_assoc, h9] at h2
    refine h2.trans (le_of_eq ?_)
    rw [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt]
    rfl
  -- the covariant derivatives
  have hD : distDφ Y Y' ≤ distDφ X X' + 2 * (S * (2 * K)) := by
    have : ∀ j, eLpNorm (fun x => Y.Dφ j x - Y'.Dφ j x) 2 volume ≤
        eLpNorm (fun x => X.Dφ j x - X'.Dφ j x) 2 volume + S * (2 * K) := by
      intro j
      have mX : AEStronglyMeasurable (fun x => X.Dφ j x - X'.Dφ j x) volume :=
        (X.memLp_Dφ j).aestronglyMeasurable.sub (X'.memLp_Dφ j).aestronglyMeasurable
      have e1 : (fun x => Y.Dφ j x - Y'.Dφ j x) =ᵐ[volume]
          (fun x => g.phase x * (X.Dφ j x - X'.Dφ j x)) +
            fun x => (g.phase x - g'.phase x) * X'.Dφ j x := by
        filter_upwards [hDφ j, hDφ' j] with x hx hx'
        simp only [Pi.add_apply, hx, hx']
        ring
      rw [eLpNorm_congr_ae e1]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
      · exact gaugeAux_eLpNorm_unit g.aestronglyMeasurable_phase
          (fun x => (g.norm_phase x).le) _
      · exact (gaugeAux_eLpNorm_phase_sub g g' _ 2).trans
          (mul_le_mul_right (hDb j) _)
    refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, distDφ]
    simp [two_mul]
  -- the Gauss tension field
  have hGG : distG Y Y' = distG X X' := by
    unfold distG
    congr 1
    · exact eLpNorm_congr_ae (hG.sub hG')
    · exact Finset.sum_congr rfl fun j _ => eLpNorm_congr_ae ((hdG j).sub (hdG' j))
  -- the potential
  have hA : distA Y Y' ≤ distA X X' + (2 * (Cs * N) + N) := by
    have h1 : ∑ k, eLpNorm (fun x => Y.a k x - Y'.a k x) 4 volume ≤
        ∑ k, eLpNorm (fun x => X.a k x - X'.a k x) 4 volume + 2 * (Cs * N) := by
      have : ∀ k, eLpNorm (fun x => Y.a k x - Y'.a k x) 4 volume ≤
          eLpNorm (fun x => X.a k x - X'.a k x) 4 volume + Cs * N := by
        intro k
        have e1 : (fun x => Y.a k x - Y'.a k x) =ᵐ[volume]
            (fun x => X.a k x - X'.a k x) + fun x => g.dχ k x - g'.dχ k x := by
          filter_upwards [hg.a k, hg'.a k] with x hx hx'
          simp only [Pi.add_apply, hx, hx']
          ring
        rw [eLpNorm_congr_ae e1]
        exact (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl (h4 k))
      refine (Finset.sum_le_sum fun k _ => this k).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]
      simp [two_mul]
    have h2 : ∑ j, ∑ k, eLpNorm (fun x => Y.da j k x - Y'.da j k x) 2 volume ≤
        ∑ j, ∑ k, eLpNorm (fun x => X.da j k x - X'.da j k x) 2 volume + N := by
      have : ∀ j k, eLpNorm (fun x => Y.da j k x - Y'.da j k x) 2 volume ≤
          eLpNorm (fun x => X.da j k x - X'.da j k x) 2 volume +
            eLpNorm (fun x => g.ddχ j k x - g'.ddχ j k x) 2 volume := by
        intro j k
        have e1 : (fun x => Y.da j k x - Y'.da j k x) =ᵐ[volume]
            (fun x => X.da j k x - X'.da j k x) + fun x => g.ddχ j k x - g'.ddχ j k x := by
          filter_upwards [hda j k, hda' j k] with x hx hx'
          simp only [Pi.add_apply, hx, hx']
          ring
        rw [eLpNorm_congr_ae e1]
        exact eLpNorm_add_le one_le_two
      refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => this j k).trans ?_
      simp only [Finset.sum_add_distrib]
      exact add_le_add le_rfl le_add_self
    unfold distA
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring
  -- the scalar field
  have hφ : normL2Linf (fun x => Y.φ x - Y'.φ x) ≤
      normL2Linf (fun x => X.φ x - X'.φ x) + S * (M * K) := by
    obtain ⟨u, -, hu, hvm, hv⟩ := gaugeAux_split X'
    have e1 : (fun x => Y.φ x - Y'.φ x) =ᵐ[volume] fun x =>
        g.phase x * (X.φ x - X'.φ x) + (g.phase x - g'.phase x) * X'.φ x := by
      filter_upwards [hg.scalar, hg'.scalar] with x hx hx'
      rw [hx, hx']
      ring
    rw [normL2Linf_congr_ae e1]
    refine (normL2Linf_add_le _ _).trans (add_le_add (Gauge.normL2Linf_phase_mul_le g _) ?_)
    refine (normL2Linf_le_add _
      (fun x => (g.phase x - g'.phase x) * (X'.φ x - u x))).trans ?_
    have e2 : (fun x => (g.phase x - g'.phase x) * X'.φ x -
        (g.phase x - g'.phase x) * (X'.φ x - u x)) =
        fun x => (g.phase x - g'.phase x) * u x := funext fun x => by ring
    rw [e2]
    have h2top : eLpNorm (fun x => X'.φ x - u x) ⊤ volume ≤ 2 := by
      rw [eLpNorm_exponent_top hvm]
      refine eLpNormEssSup_le_of_ae_bound (C := 2) (Eventually.of_forall hv) |>.trans ?_
      simp
    refine (add_le_add ((gaugeAux_eLpNorm_phase_sub g g' _ ⊤).trans
      (mul_le_mul_right h2top _)) ((gaugeAux_eLpNorm_phase_sub g g' _ 2).trans
      (mul_le_mul_right (hu.trans hchg) _))).trans ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    rw [hM]
    push_cast
    rw [add_mul, add_comm (_ * K)]
    exact add_le_add (le_mul_of_one_le_right' hK1) le_rfl
  -- the sum
  have hNK : N ≤ K * N := le_mul_of_one_le_left' hK1
  have hSK : S * K ≤ Cs * (K * N) := by
    refine (mul_le_mul_left hS K).trans (le_of_eq ?_)
    ring
  have htot : distE Y Y' ≤ distE X X' + ((Cs * (4 + M) + 2 * Cs + 1 : ℝ≥0) : ℝ≥0∞) * (K * N) := by
    unfold distE
    rw [hGG]
    refine (add_le_add (add_le_add (add_le_add hD le_rfl) hA) hφ).trans ?_
    have e1 : 2 * (S * (2 * K)) + S * (M * K) = (4 + M) * (S * K) := by ring
    have e2 : distDφ X X' + 2 * (S * (2 * K)) + distG X X' +
        (distA X X' + (2 * (Cs * N) + N)) + (normL2Linf (fun x => X.φ x - X'.φ x) +
          S * (M * K)) =
        distDφ X X' + distG X X' + distA X X' + normL2Linf (fun x => X.φ x - X'.φ x) +
          ((4 + M) * (S * K) + (2 * Cs + 1) * N) := by
      rw [← e1]
      ring
    rw [e2]
    refine add_le_add le_rfl ?_
    refine (add_le_add (mul_le_mul_right hSK _) (mul_le_mul_right hNK _)).trans (le_of_eq ?_)
    push_cast
    ring
  refine htot.trans ?_
  rw [ENNReal.coe_add 1, ENNReal.coe_one, mul_add]
  have key : ∀ c a b : ℝ≥0∞, a + c * b ≤ (1 + c) * (a + b) := by
    intro c a b
    have h1 : (1 : ℝ≥0∞) ≤ 1 + c := le_self_add
    have h2 : c ≤ 1 + c := le_add_self
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left' h1) (mul_le_mul_left h2 _)
  exact key _ _ _

end Magnetic
