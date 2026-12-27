module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Analysis.WeakPartial
import css_gwp.Magnetic.Analysis.SobolevH1
import css_gwp.Magnetic.Analysis.WeakDeriv.Mollify
import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
import css_gwp.Caloric.GeneralMetric.Mollify

/-!
# Two Sobolev embeddings on `ℝ²` for weak derivatives

`H¹ ⊂ L⁴` and `W^{1,4} ⊂ L^∞` for real functions with weak derivatives. Used for the sup bounds of
Proposition B.4.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `‖f‖_{L⁴} ≤ C (‖f‖_{L²} + ‖∇f‖_{L²})` (Ladyzhenskaya). -/
theorem eLpNorm_four_le_of_weak : ∃ C : ℝ≥0, ∀ (f : Plane → ℝ) (g : Fin 2 → Plane → ℝ),
    MemLp f 2 volume → (∀ j, MemLp (g j) 2 volume) → (∀ j, HasWeakDeriv univ (e j) f (g j)) →
    MemLp f 4 volume ∧
      eLpNorm f 4 volume ≤ C * (eLpNorm f 2 volume + ∑ j, eLpNorm (g j) 2 volume) := by
  obtain ⟨C, hC⟩ := ladyzhenskaya_H1
  refine ⟨C ^ (1 / 2 : ℝ), fun f g hf hg hw => ?_⟩
  set U : Plane → ℂ := fun x => (f x : ℂ) with hU
  set G : Fin 2 → Plane → ℂ := fun k x => (g k x : ℂ) with hG
  have hUw : ∀ k, HasWeakPartial k U (G k) := by
    intro k
    have := (hw k).clm_comp Complex.ofRealCLM
    exact ⟨locallyIntegrableOn_univ.1 this.1, locallyIntegrableOn_univ.1 this.2.1,
      fun ψ h1 h2 => this.2.2 ψ h1 h2 (subset_univ _)⟩
  have hUm : MemLp U 2 volume := hf.ofReal (K := ℂ)
  have hGm : ∀ j, MemLp (G j) 2 volume := fun j => (hg j).ofReal (K := ℂ)
  have h4 := hC U G hUm hGm hUw
  have hn : ∀ (h : Plane → ℝ) (p : ℝ≥0∞), AEStronglyMeasurable h volume →
      eLpNorm (fun x => (h x : ℂ)) p volume = eLpNorm h p volume := fun h p hm =>
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hm
      (Eventually.of_forall fun x => Complex.norm_real _)
  set S := eLpNorm f 2 volume + ∑ j, eLpNorm (g j) 2 volume with hS
  have hStop : S ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top,
    ENNReal.sum_ne_top.2 fun j _ => (hg j).eLpNorm_ne_top⟩
  have h5 : eLpNorm (fun x => ‖G 0 x‖ + ‖G 1 x‖) 2 volume ≤ ∑ j, eLpNorm (g j) 2 volume := by
    refine (eLpNorm_add_le (f := fun x => ‖G 0 x‖) (g := fun x => ‖G 1 x‖)
      one_le_two).trans_eq ?_
    rw [Fin.sum_univ_two, eLpNorm_norm _ (hGm 0).aestronglyMeasurable,
      eLpNorm_norm _ (hGm 1).aestronglyMeasurable,
      hn _ _ (hg 0).aestronglyMeasurable, hn _ _ (hg 1).aestronglyMeasurable]
  have h6 : eLpNorm f 4 volume ^ 2 ≤ C * S ^ 2 := by
    rw [← hn f 4 hf.aestronglyMeasurable]
    refine h4.trans ?_
    rw [sq, ← mul_assoc]
    refine mul_le_mul' (mul_le_mul_right ?_ _) (h5.trans le_add_self)
    rw [hn f 2 hf.aestronglyMeasurable]
    exact le_self_add
  have h7 : eLpNorm f 4 volume ≤ (C ^ (1 / 2 : ℝ) : ℝ≥0) * S := by
    have h8 := ENNReal.rpow_le_rpow h6 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have e : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 2 : ℝ) = x := fun x => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rwa [e, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e,
      ← ENNReal.coe_rpow_of_nonneg _ (by norm_num)] at h8
  refine ⟨?_, h7⟩
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    (h7.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hStop.lt_top))

/-- `‖f‖_{L^∞} ≤ C (‖f‖_{L⁴} + ‖∇f‖_{L⁴})` (Morrey). -/
theorem eLpNorm_top_le_of_weak : ∃ C : ℝ≥0, ∀ (f : Plane → ℝ) (g : Fin 2 → Plane → ℝ),
    MemLp f 4 volume → (∀ j, MemLp (g j) 4 volume) → (∀ j, HasWeakDeriv univ (e j) f (g j)) →
    eLpNorm f ⊤ volume ≤ C * (eLpNorm f 4 volume + ∑ j, eLpNorm (g j) 4 volume) := by
  have : ENNReal.HolderTriple (4 / 3) 4 1 := by
    refine ⟨?_⟩
    have h : ((3 : ℝ≥0) / 4 + 4⁻¹ : ℝ≥0) = 1 := by
      rw [← NNReal.coe_inj]; push_cast; norm_num
    have h' := congrArg (fun a : ℝ≥0 => (a : ℝ≥0∞)) h
    rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)), inv_one]
    simpa [ENNReal.coe_div, ENNReal.coe_inv] using h'
  set m : Plane → ℝ := mollifier 0 with hm
  have hmc : Continuous m := (contDiff_mollifier (E := Plane) 0).continuous
  have hmm : MemLp m (4 / 3) volume :=
    hmc.memLp_of_hasCompactSupport (hasCompactSupport_mollifier (E := Plane) 0)
  set B : ℝ≥0∞ := eLpNorm m (4 / 3) volume with hB
  have hBtop : B ≠ ⊤ := hmm.eLpNorm_ne_top
  refine ⟨B.toNNReal + mollConst.toNNReal, fun f g hf hg hw => ?_⟩
  have hfl : LocallyIntegrable f := hf.locallyIntegrable (by norm_num)
  have h0 : ∀ x, ‖moll 0 f x‖ₑ ≤ B * eLpNorm f 4 volume := by
    intro x
    rw [moll_apply]
    have hmp := Measure.measurePreserving_sub_left (volume : Measure Plane) x
    have hmx : AEStronglyMeasurable (fun y => m (x - y)) volume :=
      (hmc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have h1 := eLpNorm_smul_le_mul_eLpNorm (μ := (volume : Measure Plane)) (p := 4 / 3) (q := 4)
      (r := 1) (f := f) (φ := fun y => m (x - y)) hmx hf.aestronglyMeasurable
    have h2 : eLpNorm (fun y => m (x - y)) (4 / 3) volume = B :=
      eLpNorm_comp_measurePreserving hmm.aestronglyMeasurable hmp
    rw [h2, eLpNorm_one_eq_lintegral_eNorm
      (f := (fun y => m (x - y)) • f) (hmx.smul hf.aestronglyMeasurable)] at h1
    exact (eNorm_integral_le_lintegral_eNorm _).trans h1
  have hr : ENNReal.ofReal ((mollifierBump Plane 0).rOut ^ (1 / 2 : ℝ)) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    refine Real.rpow_le_one (mollifierBump Plane 0).rOut_pos.le ?_ (by norm_num)
    norm_num [mollifierBump]
  have hae : ∀ᵐ x, ‖f x‖ₑ ≤
      B * eLpNorm f 4 volume + mollConst * ∑ j, eLpNorm (g j) 4 volume := by
    filter_upwards [ae_enorm_moll_sub_le hw hg 0] with x hx
    have h1 : f x = moll 0 f x - (moll 0 f x - f x) := by ring
    rw [h1]
    refine eNorm_sub_le.trans (add_le_add (h0 x) (hx.trans ?_))
    refine mul_le_mul_left ?_ _
    exact (mul_le_mul_right hr _).trans_eq (mul_one _)
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_eNorm_bound hae).trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal hBtop, ENNReal.coe_toNNReal mollConst_ne_top,
    mul_add]
  exact add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)

end Magnetic
