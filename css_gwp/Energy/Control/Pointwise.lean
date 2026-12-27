module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Analysis.SobolevScalar
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise inequalities for the control parameter bound

The diamagnetic inequality for the regularised modulus `(|v|² + δ²)^{1/2}`, the covariant Sobolev
inequality `W^{1,4}(ℝ²) ⊂ L^∞`, and the fundamental theorem of calculus in heat-time for `|φ|`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

public section

namespace Magnetic

/-- `|⟨v, w⟩| / (|v|² + δ²)^{1/2} ≤ |w - i a v|` for a real number `a`. -/
private theorem control_abs_inner_div_le (v w : ℂ) (a δ : ℝ) :
    |⟪v, w⟫ / √(‖v‖ ^ 2 + δ ^ 2)| ≤ ‖w - Complex.I * (a : ℂ) * v‖ := by
  have h0 : ⟪v, Complex.I * (a : ℂ) * v⟫ = 0 := by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have h1 : ⟪v, w⟫ = ⟪v, w - Complex.I * (a : ℂ) * v⟫ := by rw [inner_sub_right, h0, sub_zero]
  have h2 : ‖v‖ ≤ √(‖v‖ ^ 2 + δ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg δ))
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), h1]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (norm_nonneg _) ?_
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- The covariant Sobolev inequality `W^{1,4}(ℝ²) ⊂ L^∞`: for smooth `v` and `a`,
`|v(x)| ≤ C ‖v‖₄^{1/2} (∑_j ‖𝐃_j v‖₄)^{1/2}`. -/
theorem control_sobolev : ∃ C : ℝ≥0, ∀ (a : Plane → Plane →L[ℝ] ℝ) (v : Plane → ℂ),
    ContDiff ℝ ∞ v → ContDiff ℝ ∞ a → MemLp v 4 volume →
    (∀ j, MemLp (covD a (e j) v) 4 volume) → ∀ x, ‖v x‖ₑ ≤
      C * eLpNorm v 4 volume ^ (1 / 2 : ℝ) *
        (∑ j, eLpNorm (covD a (e j) v) 4 volume) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := sobolev_scalar_Linfty
  refine ⟨C, fun a v hv ha h4 hD x => ?_⟩
  set R : ℝ≥0∞ := C * eLpNorm v 4 volume ^ (1 / 2 : ℝ) *
    (∑ j, eLpNorm (covD a (e j) v) 4 volume) ^ (1 / 2 : ℝ) with hR
  -- the regularised modulus
  have key : ∀ δ : ℝ, 0 < δ → ∀ y, ‖√(‖v y‖ ^ 2 + δ ^ 2) - δ‖ₑ ≤ R := by
    intro δ hδ
    set u : Plane → ℝ := fun y => √(‖v y‖ ^ 2 + δ ^ 2) - δ with hu
    have hpos : ∀ y, 0 < ‖v y‖ ^ 2 + δ ^ 2 := fun y => by positivity
    have hus : ContDiff ℝ ∞ u := ((hv.norm_sq ℝ |>.add contDiff_const).sqrt
      fun y => (hpos y).ne').sub contDiff_const
    have hle : ∀ y, ‖u y‖ ≤ ‖v y‖ := by
      intro y
      have h1 : δ ≤ √(‖v y‖ ^ 2 + δ ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      have h2 : √(‖v y‖ ^ 2 + δ ^ 2) ≤ ‖v y‖ + δ := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [mul_nonneg (norm_nonneg (v y)) hδ.le]
      rw [hu, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)]
      linarith
    have hder : ∀ (j : Fin 2) y, ‖fderiv ℝ u y (e j)‖ ≤ ‖covD a (e j) v y‖ := by
      intro j y
      have h1 := (((hv.differentiable (by simp) y).hasFDerivAt.norm_sq.add_const
        (δ ^ 2)).sqrt (hpos y).ne').sub_const δ
      have h2 : fderiv ℝ u y (e j) =
          ⟪v y, fderiv ℝ v y (e j)⟫ / √(‖v y‖ ^ 2 + δ ^ 2) := by
        rw [hu, h1.fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      rw [h2, Real.norm_eq_abs]
      exact control_abs_inner_div_le _ _ _ _
    have hmu : MemLp u 4 volume :=
      h4.mono hus.continuous.aestronglyMeasurable (Eventually.of_forall hle)
    have hcg : ∀ j, Continuous fun y => fderiv ℝ u y (e j) := fun j =>
      (hus.continuous_fderiv (by simp)).clm_apply continuous_const
    have hmg : ∀ j, MemLp (fun y => fderiv ℝ u y (e j)) 4 volume := fun j =>
      (hD j).mono (hcg j).aestronglyMeasurable (Eventually.of_forall (hder j))
    have h := hC u (fun j y => fderiv ℝ u y (e j)) hmu
      (fun j => hasWeakDeriv_of_contDiffOn isOpen_univ
        (hus.of_le (by exact_mod_cast le_top)).contDiffOn (e j)) hmg
    have hb : eLpNorm u ⊤ volume ≤ R := by
      refine h.trans ?_
      rw [hR]
      gcongr with j
      · exact eLpNorm_mono hus.continuous.aestronglyMeasurable hle
      · exact eLpNorm_mono (hcg j).aestronglyMeasurable (hder j)
    have hae : ∀ᵐ y ∂(volume : Measure Plane), ‖u y‖ₑ ≤ R := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup u volume] with y hy
      exact hy.trans (by rwa [← eLpNorm_exponent_top hus.continuous.aestronglyMeasurable])
    have hcl : IsClosed {y | ‖u y‖ₑ ≤ R} := isClosed_le hus.continuous.eNorm continuous_const
    intro y
    exact hcl.closure_subset_iff.2 Subset.rfl (Measure.dense_of_ae hae y)
  have hlim : Tendsto (fun δ : ℝ => ‖√(‖v x‖ ^ 2 + δ ^ 2) - δ‖ₑ) (𝓝[>] 0) (𝓝 ‖v x‖ₑ) := by
    have h1 : Continuous fun δ : ℝ => ‖√(‖v x‖ ^ 2 + δ ^ 2) - δ‖ₑ := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.sqrt_sq (norm_nonneg (v x))] using h2
  exact le_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ using key δ hδ x)

/-- The fundamental theorem of calculus for the modulus: if `f' - i a f` is bounded by `m` on
`(0, b)`, then `|f(0)| ≤ |f(b)| + ∫_0^b m`. -/
theorem control_ftc {b : ℝ} (hb : 0 ≤ b) {f f' : ℝ → ℂ} {a m : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 b)) (hm : Continuous m)
    (hf' : ∀ s ∈ Ioo 0 b, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Ioo 0 b, ‖f' s - Complex.I * (a s : ℂ) * f s‖ ≤ m s) :
    ‖f 0‖ ≤ ‖f b‖ + ∫ s in (0 : ℝ)..b, m s := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set g : ℝ → ℝ := fun s => √(‖f s‖ ^ 2 + δ ^ 2) + ∫ r in (0 : ℝ)..s, m r with hg
  have hpos : ∀ s, 0 < ‖f s‖ ^ 2 + δ ^ 2 := fun s => by positivity
  have hprim : ∀ s, HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, m r) (m s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable _ _)
      (hm.stronglyMeasurableAtFilter _ _) hm.continuousAt
  have hgc : ContinuousOn g (Icc 0 b) :=
    ((hf.norm.pow 2).add continuousOn_const).sqrt.add
      (continuous_iff_continuousAt.2 fun s => (hprim s).continuousAt).continuousOn
  have hgd : ∀ s ∈ Ioo 0 b, HasDerivAt g
      (⟪f s, f' s⟫ / √(‖f s‖ ^ 2 + δ ^ 2) + m s) s := by
    intro s hs
    have h1 := (((hf' s hs).norm_sq.add_const (δ ^ 2)).sqrt (hpos s).ne')
    refine (h1.add (hprim s)).congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hgc ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hgd s hs).deriv]
      have h1 := abs_le.1 ((control_abs_inner_div_le (f s) (f' s) (a s) δ).trans (hle s hs))
      linarith [h1.1]
  have h := hmono (left_mem_Icc.2 hb) (right_mem_Icc.2 hb) hb
  simp only [hg, intervalIntegral.integral_same, add_zero] at h
  have h1 : ‖f 0‖ ≤ √(‖f 0‖ ^ 2 + δ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg δ))
  have h2 : √(‖f b‖ ^ 2 + δ ^ 2) ≤ ‖f b‖ + δ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (norm_nonneg (f b)) hδ.le]
  linarith

end Magnetic
