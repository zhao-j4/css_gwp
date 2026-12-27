module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Analysis.WeakDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/-!
# Scalar field decomposition (after Gérard)

A field `Φ` with `1 - |Φ|² ∈ L²(ℝ²)` splits as `Φ = f + g` with `f ∈ L^∞` and `g ∈ L²`, and the
splitting is compatible with covariant derivatives. Here `f = η(|Φ|²) Φ` for a smooth cutoff `η`
equal to `1` on `(-∞, 4]` and to `0` on `[9, ∞)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate RealInnerProductSpace

public section

namespace Magnetic

/-- The cutoff in the squared modulus: `1` for `t ≤ 4`, `0` for `t ≥ 9`. -/
private noncomputable def gerardEta (t : ℝ) : ℝ := Real.smoothTransition ((9 - t) / 5)

/-- The truncation `z ↦ η(|z|²) z`. -/
private noncomputable def gerardF (z : ℂ) : ℂ := gerardEta (‖z‖ ^ 2) • z

private lemma contDiff_gerardEta : ContDiff ℝ ∞ gerardEta :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

private lemma contDiff_gerardF : ContDiff ℝ ∞ gerardF :=
  (contDiff_gerardEta.comp (contDiff_norm_sq ℝ)).smul contDiff_id

private lemma gerardEta_nonneg (t : ℝ) : 0 ≤ gerardEta t := Real.smoothTransition.nonneg _

private lemma gerardEta_le_one (t : ℝ) : gerardEta t ≤ 1 := Real.smoothTransition.le_one _

private lemma gerardF_eq_zero {z : ℂ} (hz : 3 < ‖z‖) : gerardF z = 0 := by
  have h : gerardEta (‖z‖ ^ 2) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 9 ≤ ‖z‖ ^ 2 := by nlinarith only [hz]
    linarith only [this]
  rw [gerardF, h, zero_smul]

private lemma norm_gerardF_le_norm (z : ℂ) : ‖gerardF z‖ ≤ ‖z‖ := by
  rw [gerardF, norm_smul, Real.norm_of_nonneg (gerardEta_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (gerardEta_le_one _)

private lemma norm_gerardF_le_three (z : ℂ) : ‖gerardF z‖ ≤ 3 := by
  rcases le_or_gt ‖z‖ 3 with h | h
  · exact (norm_gerardF_le_norm z).trans h
  · rw [gerardF_eq_zero h, norm_zero]; norm_num

private lemma norm_sub_gerardF_le (z : ℂ) : ‖z - gerardF z‖ ≤ ‖1 - ‖z‖ ^ 2‖ := by
  rcases le_or_gt ‖z‖ 2 with h | h
  · have h1 : gerardEta (‖z‖ ^ 2) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have : ‖z‖ ^ 2 ≤ 4 := by nlinarith only [h, norm_nonneg z]
      linarith only [this]
    rw [gerardF, h1, one_smul, sub_self, norm_zero]
    exact norm_nonneg _
  · have h1 : z - gerardF z = (1 - gerardEta (‖z‖ ^ 2)) • z := by
      rw [gerardF, sub_smul, one_smul]
    rw [h1, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (gerardEta_le_one _)), Real.norm_eq_abs,
      abs_sub_comm]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ (gerardEta_nonneg _))).trans (le_trans ?_ (le_abs_self _))
    nlinarith only [h]

private lemma exists_fderiv_gerardF_bound : ∃ C : ℝ≥0, ∀ z, ‖fderiv ℝ gerardF z‖ ≤ C := by
  have hc : HasCompactSupport gerardF := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 3)
      fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    by_contra! h
    exact hz (gerardF_eq_zero h)
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (contDiff_gerardF.continuous_fderiv (by simp))
  exact ⟨C.toNNReal, fun z => (hC z).trans (Real.le_coe_toNNReal C)⟩

/-- Gauge equivariance of the truncation at the level of derivatives:
`DF(z)[i a z] = i a F(z)` for real `a`. -/
private lemma fderiv_gerardF_rotate (z : ℂ) (a : ℝ) :
    fderiv ℝ gerardF z (Complex.I * (a : ℂ) * z) = Complex.I * (a : ℂ) * gerardF z := by
  have h1 : HasFDerivAt (fun w : ℂ => gerardEta (‖w‖ ^ 2))
      (deriv gerardEta (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z :=
    ((contDiff_gerardEta.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt z
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 : HasFDerivAt gerardF _ z := h1.smul (hasFDerivAt_id z)
  have h0 : ⟪z, Complex.I * (a : ℂ) * z⟫ = 0 := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [h2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h0,
    smul_zero, zero_smul, add_zero, ContinuousLinearMap.id_apply, gerardF, mul_smul_comm]

/-- **Scalar field decomposition** (paper, scalar field decomposition lemma, after Gérard):
`Φ = f + g` with `‖f‖_∞ ≤ 3`, `‖g‖_2 ≤ ‖1 - |Φ|²‖_2`, and if the covariant derivatives of `Φ`
are square integrable then so are those of `f` and `g`, with the corresponding bounds. -/
theorem scalar_field_decomposition : ∃ C : ℝ≥0, ∀ Φ : Plane → ℂ, LocallyIntegrable Φ →
    MemLp (fun x => 1 - ‖Φ x‖ ^ 2) 2 volume →
    ∃ f g : Plane → ℂ, (∀ x, Φ x = f x + g x) ∧
      AEStronglyMeasurable f volume ∧ AEStronglyMeasurable g volume ∧
      eLpNorm f ⊤ volume ≤ 3 ∧
      eLpNorm g 2 volume ≤ eLpNorm (fun x => 1 - ‖Φ x‖ ^ 2) 2 volume ∧
      ∀ (A : Plane → Plane →L[ℝ] ℝ) (DΦ : Fin 2 → Plane → ℂ),
        (∀ j, HasWeakCovD univ A (e j) Φ (DΦ j)) → (∀ j, MemLp (DΦ j) 2 volume) →
        ∃ Df Dg : Fin 2 → Plane → ℂ,
          (∀ j, HasWeakCovD univ A (e j) f (Df j)) ∧ (∀ j, HasWeakCovD univ A (e j) g (Dg j)) ∧
          eLpNorm f ⊤ volume + ∑ j, eLpNorm (Df j) 2 volume ≤
            C * (1 + ∑ j, eLpNorm (DΦ j) 2 volume) ∧
          eLpNorm g 2 volume + ∑ j, eLpNorm (Dg j) 2 volume ≤
            C * (eLpNorm (fun x => 1 - ‖Φ x‖ ^ 2) 2 volume + ∑ j, eLpNorm (DΦ j) 2 volume) := by
  obtain ⟨C, hC⟩ := exists_fderiv_gerardF_bound
  refine ⟨C + 3, fun Φ hΦ _ => ?_⟩
  have hΦm : AEStronglyMeasurable Φ volume := hΦ.aestronglyMeasurable
  have hFc : Continuous gerardF := contDiff_gerardF.continuous
  have hfm : AEStronglyMeasurable (fun x => gerardF (Φ x)) volume :=
    hFc.comp_aestronglyMeasurable hΦm
  have hgm : AEStronglyMeasurable (fun x => Φ x - gerardF (Φ x)) volume := hΦm.sub hfm
  have hf : eLpNorm (fun x => gerardF (Φ x)) ⊤ volume ≤ 3 := by
    refine (eLpNorm_le_of_ae_bound hfm
      (Eventually.of_forall fun x => norm_gerardF_le_three (Φ x))).trans_eq ?_
    simp
  have hg : eLpNorm (fun x => Φ x - gerardF (Φ x)) 2 volume ≤
      eLpNorm (fun x => 1 - ‖Φ x‖ ^ 2) 2 volume :=
    eLpNorm_mono_ae hgm (Eventually.of_forall fun x => norm_sub_gerardF_le (Φ x))
  refine ⟨fun x => gerardF (Φ x), fun x => Φ x - gerardF (Φ x), fun x => by ring, hfm, hgm, hf, hg,
    fun A DΦ hD hL => ?_⟩
  set Df : Fin 2 → Plane → ℂ := fun j x => fderiv ℝ gerardF (Φ x) (DΦ j x) with hDf
  have hDfm : ∀ j, AEStronglyMeasurable (Df j) volume := fun j => by
    have hdF : Continuous fun q : ℂ × ℂ => fderiv ℝ gerardF q.1 q.2 :=
      ((contDiff_gerardF.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
    exact hdF.comp_aestronglyMeasurable (hΦm.prodMk (hL j).aestronglyMeasurable)
  have hDfb : ∀ j x, ‖Df j x‖ ≤ C * ‖DΦ j x‖ := fun j x =>
    ((fderiv ℝ gerardF (Φ x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have hAf : ∀ j, LocallyIntegrableOn (fun x => (A x (e j) : ℂ) * gerardF (Φ x)) univ := by
    intro j
    have heq : (fun x => (A x (e j) : ℂ) * gerardF (Φ x)) =
        fun x => gerardEta (‖Φ x‖ ^ 2) • ((A x (e j) : ℂ) * Φ x) := by
      funext x
      rw [gerardF, mul_smul_comm]
    have hη : AEStronglyMeasurable (fun x => gerardEta (‖Φ x‖ ^ 2)) (volume.restrict univ) :=
      (contDiff_gerardEta.continuous.comp (continuous_norm.pow 2)).comp_aestronglyMeasurable
        hΦm.restrict
    rw [heq]
    refine locallyIntegrableOn_of_le (hD j).1.norm
      (hη.smul (hD j).1.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (gerardEta_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (gerardEta_le_one _)
  have hfD : ∀ j, HasWeakCovD univ A (e j) (fun x => gerardF (Φ x)) (Df j) := by
    intro j
    refine ⟨hAf j, ?_⟩
    refine ((hD j).2.comp_smooth isOpen_univ (contDiff_gerardF.of_le (by exact_mod_cast le_top))
      hC).congr_right MeasurableSet.univ fun x _ => ?_
    simp only [map_add, fderiv_gerardF_rotate, hDf]
  have hgD : ∀ j, HasWeakCovD univ A (e j) (fun x => Φ x - gerardF (Φ x))
      (fun x => DΦ j x - Df j x) := by
    intro j
    refine ⟨?_, ((hD j).2.sub (hfD j).2).congr_right MeasurableSet.univ fun x _ => by ring⟩
    refine ((hD j).1.sub (hAf j)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  refine ⟨Df, fun j x => DΦ j x - Df j x, hfD, hgD, ?_, ?_⟩
  · have h1 : ∀ j, eLpNorm (Df j) 2 volume ≤ C * eLpNorm (DΦ j) 2 volume := fun j =>
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (hDfm j)
        (Eventually.of_forall fun x => by exact_mod_cast hDfb j x) 2
    refine (add_le_add hf (Finset.sum_le_sum fun j _ => h1 j)).trans ?_
    rw [← Finset.mul_sum, mul_add, mul_one, ENNReal.coe_add]
    exact add_le_add le_add_self (mul_le_mul_left le_self_add _)
  · have h1 : ∀ j, eLpNorm (fun x => DΦ j x - Df j x) 2 volume ≤
        ((1 + C : ℝ≥0) : ℝ≥0∞) * eLpNorm (DΦ j) 2 volume := fun j => by
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        ((hL j).aestronglyMeasurable.sub (hDfm j)) (Eventually.of_forall fun x => ?_) 2
      have : ‖DΦ j x - Df j x‖ ≤ (1 + C) * ‖DΦ j x‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [add_mul, one_mul]
        exact add_le_add le_rfl (hDfb j x)
      exact_mod_cast this
    refine (add_le_add hg (Finset.sum_le_sum fun j _ => h1 j)).trans ?_
    rw [← Finset.mul_sum, mul_add]
    refine add_le_add (le_mul_of_one_le_left' ?_) (mul_le_mul_left ?_ _)
    · exact_mod_cast (le_add_left (by norm_num : (1 : ℝ≥0) ≤ 3))
    · exact_mod_cast (show 1 + C ≤ C + 3 by
        rw [add_comm]; exact add_le_add le_rfl (by norm_num))

end Magnetic
