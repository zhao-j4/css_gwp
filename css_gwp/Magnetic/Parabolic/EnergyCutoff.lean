module

public import css_gwp.Magnetic.Parabolic.Norms
public import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.Calculus
import css_gwp.Magnetic.ParabolicBochner

/-!
# The localised energy inequality for the magnetic heat equation

For a cutoff `χ ∈ C_c^∞(ℝ²)` and a smooth `U` on `(0, S) × ℝ²` the function
`s ↦ ∫ χ² |U(s)|²` is continuously differentiable on `(0, S)`, and
`∂_s ∫ χ² |U|² ≤ 2 ∫ χ² |U| |N| - ∑ₗ ∫ χ² |𝐃ₗ U|² + 4 ∑ₗ ∫ (∂ₗ χ)² |U|²`, `N = parOp A U`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Integrals against a cutoff -/

variable {S : ℝ} {η : Plane → ℝ} {f : HPlane → ℝ}

theorem continuous_cutoff_mul (hη : Continuous η) (hf : ContinuousOn f (slab S)) {s : ℝ}
    (hs : s ∈ Ioo 0 S) : Continuous fun x : Plane => η x * f (s, x) :=
  hη.mul (continuous_slice_of_continuousOn_slab hf hs)

theorem integrable_cutoff_mul (hη : Continuous η) (hc : HasCompactSupport η)
    (hf : ContinuousOn f (slab S)) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    Integrable (fun x : Plane => η x * f (s, x)) :=
  (continuous_cutoff_mul hη hf hs).integrable_of_hasCompactSupport hc.mul_right

/-- `s ↦ ∫ η(x) f(s, x) dx` is continuous on `(0, S)`. -/
theorem continuousOn_integral_cutoff (hη : Continuous η) (hc : HasCompactSupport η)
    (hf : ContinuousOn f (slab S)) :
    ContinuousOn (fun s : ℝ => ∫ x, η x * f (s, x)) (Ioo 0 S) := by
  refine continuousOn_integral_of_compact_support (f := fun (s : ℝ) (x : Plane) => η x * f (s, x))
    hc ?_ fun s x _ hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  exact (hη.comp continuous_snd).continuousOn.mul hf

/-- Differentiation of `s ↦ ∫ η(x) f(s, x) dx` under the integral sign. -/
theorem hasDerivAt_integral_cutoff (hη : Continuous η) (hc : HasCompactSupport η)
    (hf : ContDiffOn ℝ ∞ f (slab S)) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    HasDerivAt (fun s : ℝ => ∫ x, η x * f (s, x)) (∫ x, η x * fderiv ℝ f (s, x) es) s := by
  have hf' : ContinuousOn (fun z => fderiv ℝ f z es) (slab S) :=
    ((hf.fderiv_of_isOpen (m := ∞) (isOpen_slab S) (by simp)).clm_apply
      contDiffOn_const).continuousOn
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo (a := (0 : ℝ)) (b := S)) s hs
  set K : Set ℝ := Metric.closedBall s (δ / 2) with hK
  have hKS : K ⊆ Ioo 0 S := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hKn : K ∈ 𝓝 s := Metric.closedBall_mem_nhds s (by linarith)
  -- a uniform bound on the compact set `K × supp η`
  have hcpt : IsCompact (K ×ˢ tsupport η) := (isCompact_closedBall s (δ / 2)).prod hc
  have hcont : ContinuousOn (fun z : HPlane => η z.2 * fderiv ℝ f z es) (K ×ˢ tsupport η) :=
    (hη.comp continuous_snd).continuousOn.mul (hf'.mono fun z hz => mem_slab.2 (hKS hz.1))
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hcont
  have hbd : ∀ x : Plane, ∀ t ∈ K, ‖η x * fderiv ℝ f (t, x) es‖ ≤
      (tsupport η).indicator (fun _ => C) x := by
    intro x t ht
    by_cases hx : x ∈ tsupport η
    · rw [indicator_of_mem hx]
      exact hC (t, x) ⟨ht, hx⟩
    · simp [image_eq_zero_of_notMem_tsupport hx, indicator_of_notMem hx]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Plane))
    (F := fun (t : ℝ) (x : Plane) => η x * f (t, x))
    (F' := fun (t : ℝ) (x : Plane) => η x * fderiv ℝ f (t, x) es)
    (bound := (tsupport η).indicator fun _ => C) hKn ?_ ?_ ?_ (Eventually.of_forall hbd) ?_ ?_).2
  · filter_upwards [hKn] with t ht
    exact (continuous_cutoff_mul hη hf.continuousOn (hKS ht)).aestronglyMeasurable
  · exact integrable_cutoff_mul hη hc hf.continuousOn hs
  · exact (continuous_cutoff_mul hη hf' hs).aestronglyMeasurable
  · rw [integrable_indicator_iff (isClosed_tsupport η).measurableSet]
    exact integrableOn_const hc.measure_ne_top
  · refine Eventually.of_forall fun x t ht => HasDerivAt.const_mul (η x) ?_
    have h1 : HasFDerivAt f (fderiv ℝ f (t, x)) (t, x) :=
      ((hf.differentiableOn (by simp)).differentiableAt
        ((isOpen_slab S).mem_nhds (mem_slab.2 (hKS ht)))).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => ((t, x) : HPlane)) es t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact h1.comp_hasDerivAt t h2

private lemma fderiv_slice_e {g : HPlane → ℝ} {s : ℝ} {x : Plane}
    (hg : DifferentiableAt ℝ g (s, x)) (l : Fin 2) :
    fderiv ℝ (fun y : Plane => g (s, y)) x (e l) = fderiv ℝ g (s, x) (ex l) :=
  fderiv_slice hg (e l)

/-- Integration by parts in `x` against a cutoff. -/
theorem integral_cutoff_fderiv (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hf : ContDiffOn ℝ ∞ f (slab S)) {s : ℝ} (hs : s ∈ Ioo 0 S) (l : Fin 2) :
    ∫ x, η x * fderiv ℝ f (s, x) (ex l) = -∫ x, fderiv ℝ η x (e l) * f (s, x) := by
  have hf' : ContinuousOn (fun z => fderiv ℝ f z (ex l)) (slab S) :=
    ((hf.fderiv_of_isOpen (m := ∞) (isOpen_slab S) (by simp)).clm_apply
      contDiffOn_const).continuousOn
  have hd : ∀ x : Plane, DifferentiableAt ℝ f (s, x) := fun x =>
    (hf.differentiableOn (by simp)).differentiableAt
      ((isOpen_slab S).mem_nhds (mem_slab.2 hs))
  have hη' : Continuous fun x => fderiv ℝ η x (e l) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc' : HasCompactSupport fun x => fderiv ℝ η x (e l) := hc.fderiv_apply ℝ (e l)
  have hdy : ∀ x : Plane, DifferentiableAt ℝ (fun y : Plane => f (s, y)) x := fun x =>
    (hd x).comp x (hasFDerivAt_prodMk_right s x).differentiableAt
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := η) (g := fun y : Plane => f (s, y)) (v := e l)
    (integrable_cutoff_mul hη' hc' hf.continuousOn hs)
    (by
      simp only [fderiv_slice_e (hd _)]
      exact integrable_cutoff_mul hη.continuous hc hf' hs)
    (integrable_cutoff_mul hη.continuous hc hf.continuousOn hs)
    (fun x _ => (hη.differentiable (by simp)) x) (fun x _ => hdy x)
  simpa only [fderiv_slice_e (hd _)] using h

/-! ### The energy density -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → E →L[ℝ] ℝ} {Φ Ψ : E → ℂ}
  {x : E}

end Pointwise

/-- The flux density `Re(conj U 𝐃ₗ U)`. -/
@[expose] noncomputable def flux (A : HPlane → HPlane →L[ℝ] ℝ) (U : HPlane → ℂ) (l : Fin 2) (z : HPlane) : ℝ :=
  (conj (U z) * covD A (ex l) U z).re

variable {A : HPlane → HPlane →L[ℝ] ℝ} {U : HPlane → ℂ}

theorem contDiffOn_normSq (hU : ContDiffOn ℝ ∞ U (slab S)) :
    ContDiffOn ℝ ∞ (fun z => ‖U z‖ ^ 2) (slab S) := hU.norm_sq ℝ

theorem contDiffOn_flux (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S))
    (l : Fin 2) : ContDiffOn ℝ ∞ (flux A U l) (slab S) :=
  Complex.reCLM.contDiff.comp_contDiffOn
    ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hU).mul
      (contDiffOn_covD (isOpen_slab S) hA hU (ex l)))

/-- The local energy identity
`∂_s |U|² = 2 Re(conj U N) + ∑ₗ (2 ∂ₗ Re(conj U 𝐃ₗ U) - 2 |𝐃ₗ U|²)`, `N = parOp A U`. -/
theorem fderiv_normSq_es (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S))
    {z : HPlane} (hz : z ∈ slab S) :
    fderiv ℝ (fun z => ‖U z‖ ^ 2) z es = 2 * (conj (U z) * parOp A U z).re +
      ∑ l, (2 * fderiv ℝ (flux A U l) z (ex l) - 2 * ‖covD A (ex l) U z‖ ^ 2) := by
  have hn := (isOpen_slab S).mem_nhds hz
  have hUd : DifferentiableAt ℝ U z := (hU.differentiableOn (by simp)).differentiableAt hn
  have hDd : ∀ l, DifferentiableAt ℝ (covD A (ex l) U) z := fun l =>
    ((contDiffOn_covD (isOpen_slab S) hA hU (ex l)).differentiableOn (by simp)).differentiableAt hn
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = (conj w * w).re := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
  have h1 : fderiv ℝ (fun z => ‖U z‖ ^ 2) z es = 2 * (conj (U z) * covD A es U z).re := by
    simp only [hsq]
    rw [fderiv_re_conj_mul (A := A) hUd hUd es]
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h2 : ∀ l, fderiv ℝ (flux A U l) z (ex l) = ‖covD A (ex l) U z‖ ^ 2 +
      (conj (U z) * covD A (ex l) (covD A (ex l) U) z).re := fun l => by
    have h := fderiv_re_conj_mul (A := A) hUd (hDd l) (ex l)
    rw [Complex.add_re, ← hsq] at h
    exact h
  have h3 : covD A es U z = parOp A U z + ∑ l, covD A (ex l) (covD A (ex l) U) z := by
    simp [parOp, covLap]
  rw [h1, h3]
  simp only [h2, Fin.sum_univ_two, mul_add, Complex.add_re]
  ring

/-- **Localised energy inequality.** For `χ ∈ C_c^∞(ℝ²)` and `0 < s < S`,
`∫ χ² ∂_s |U|² ≤ 2 ∫ χ² |U| |N| - ∑ₗ ∫ χ² |𝐃ₗ U|² + 4 ∑ₗ ∫ (∂ₗ χ)² |U|²`. -/
theorem integral_cutoff_deriv_le {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ ∞ U (slab S)) {s : ℝ}
    (hs : s ∈ Ioo 0 S) :
    ∫ x, χ x ^ 2 * fderiv ℝ (fun z => ‖U z‖ ^ 2) (s, x) es ≤
      2 * (∫ x, χ x ^ 2 * (‖U (s, x)‖ * ‖parOp A U (s, x)‖)) -
        (∑ l, ∫ x, χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2) +
        4 * ∑ l, ∫ x, fderiv ℝ χ x (e l) ^ 2 * ‖U (s, x)‖ ^ 2 := by
  have hχ2 : ContDiff ℝ ∞ (fun x => χ x ^ 2) := hχ.pow 2
  have hc2 : HasCompactSupport (fun x => χ x ^ 2) := by
    simp only [pow_two]
    exact hc.mul_right (f' := χ)
  have hDc : ∀ l, Continuous fun x => fderiv ℝ χ x (e l) := fun l =>
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcD : ∀ l, HasCompactSupport fun x => fderiv ℝ χ x (e l) ^ 2 := fun l => by
    simp only [pow_two]
    exact (hc.fderiv_apply ℝ (e l)).mul_right (f' := fun x => fderiv ℝ χ x (e l))
  have hopen := isOpen_slab S
  have hNc : ContinuousOn (parOp A U) (slab S) := (contDiffOn_parOp hopen hA hU).continuousOn
  have hDU : ∀ l, ContinuousOn (covD A (ex l) U) (slab S) := fun l =>
    (contDiffOn_covD hopen hA hU (ex l)).continuousOn
  have hfl : ∀ l, ContinuousOn (fun z => fderiv ℝ (flux A U l) z (ex l)) (slab S) := fun l =>
    (((contDiffOn_flux hA hU l).fderiv_of_isOpen (m := ∞) hopen (by simp)).clm_apply
      contDiffOn_const).continuousOn
  have hUN : ContinuousOn (fun z => (conj (U z) * parOp A U z).re) (slab S) :=
    Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hU.continuousOn).mul hNc)
  have hi1 := integrable_cutoff_mul hχ2.continuous hc2 hUN hs
  have hi2 := fun l => integrable_cutoff_mul hχ2.continuous hc2 (hfl l) hs
  have hi3 : ∀ l, Integrable fun x => χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2 := fun l =>
    integrable_cutoff_mul (f := fun z => ‖covD A (ex l) U z‖ ^ 2) hχ2.continuous hc2
      ((hDU l).norm.pow 2) hs
  have hi4 : ∀ l, Integrable fun x => fderiv ℝ χ x (e l) ^ 2 * ‖U (s, x)‖ ^ 2 := fun l =>
    integrable_cutoff_mul (η := fun x => fderiv ℝ χ x (e l) ^ 2) (f := fun z => ‖U z‖ ^ 2)
      ((hDc l).pow 2) (hcD l) (hU.continuousOn.norm.pow 2) hs
  have hi5 : Integrable fun x => χ x ^ 2 * (‖U (s, x)‖ * ‖parOp A U (s, x)‖) :=
    integrable_cutoff_mul (f := fun z => ‖U z‖ * ‖parOp A U z‖) hχ2.continuous hc2
      (hU.continuousOn.norm.mul hNc.norm) hs
  -- the identity
  have hid : ∫ x, χ x ^ 2 * fderiv ℝ (fun z => ‖U z‖ ^ 2) (s, x) es =
      2 * (∫ x, χ x ^ 2 * (conj (U (s, x)) * parOp A U (s, x)).re) +
        ∑ l, (2 * (∫ x, χ x ^ 2 * fderiv ℝ (flux A U l) (s, x) (ex l)) -
          2 * ∫ x, χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2) := by
    have h1 : ∀ x, χ x ^ 2 * fderiv ℝ (fun z => ‖U z‖ ^ 2) (s, x) es =
        2 * (χ x ^ 2 * (conj (U (s, x)) * parOp A U (s, x)).re) +
        ∑ l, (2 * (χ x ^ 2 * fderiv ℝ (flux A U l) (s, x) (ex l)) -
          2 * (χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2)) := fun x => by
      rw [fderiv_normSq_es hA hU (mem_slab.2 hs)]
      simp only [Fin.sum_univ_two]
      ring
    have hi7 : ∀ l, Integrable fun x => 2 * (χ x ^ 2 * fderiv ℝ (flux A U l) (s, x) (ex l)) -
        2 * (χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2) := fun l =>
      ((hi2 l).const_mul 2).sub ((hi3 l).const_mul 2)
    simp only [h1]
    rw [integral_add (hi1.const_mul 2) (integrable_finsetSum _ fun l _ => hi7 l),
      integral_finsetSum _ fun l _ => hi7 l, integral_const_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_sub ((hi2 l).const_mul 2) ((hi3 l).const_mul 2), integral_const_mul,
      integral_const_mul]
  -- the source term
  have hN : ∫ x, χ x ^ 2 * (conj (U (s, x)) * parOp A U (s, x)).re ≤
      ∫ x, χ x ^ 2 * (‖U (s, x)‖ * ‖parOp A U (s, x)‖) := by
    refine integral_mono hi1 hi5 fun x => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_conj]
  -- the flux terms
  have hF : ∀ l, 2 * (∫ x, χ x ^ 2 * fderiv ℝ (flux A U l) (s, x) (ex l)) ≤
      (∫ x, χ x ^ 2 * ‖covD A (ex l) U (s, x)‖ ^ 2) +
        4 * ∫ x, fderiv ℝ χ x (e l) ^ 2 * ‖U (s, x)‖ ^ 2 := by
    intro l
    rw [integral_cutoff_fderiv hχ2 hc2 (contDiffOn_flux hA hU l) hs l, ← integral_neg,
      ← integral_const_mul, ← integral_const_mul, ← integral_add (hi3 l) ((hi4 l).const_mul 4)]
    have hc3 : HasCompactSupport fun x => fderiv ℝ (fun x => χ x ^ 2) x (e l) :=
      hc2.fderiv_apply ℝ (e l)
    have hi6 := integrable_cutoff_mul
      ((hχ2.continuous_fderiv (by simp)).clm_apply continuous_const) hc3
      (contDiffOn_flux hA hU l).continuousOn hs
    refine integral_mono (hi6.neg.const_mul 2) ((hi3 l).add ((hi4 l).const_mul 4)) fun x => ?_
    have hd : fderiv ℝ (fun x => χ x ^ 2) x (e l) = 2 * χ x * fderiv ℝ χ x (e l) := by
      rw [(((hχ.differentiable (by simp)) x).hasFDerivAt.pow 2).fderiv]
      simp
    have hq : |flux A U l (s, x)| ≤ ‖U (s, x)‖ * ‖covD A (ex l) U (s, x)‖ := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_conj]
    simp only [hd]
    have h1 : -(χ x * fderiv ℝ χ x (e l) * flux A U l (s, x)) ≤
        |χ x| * |fderiv ℝ χ x (e l)| * (‖U (s, x)‖ * ‖covD A (ex l) U (s, x)‖) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
    have h2 := sq_nonneg (|χ x| * ‖covD A (ex l) U (s, x)‖ -
      2 * (|fderiv ℝ χ x (e l)| * ‖U (s, x)‖))
    have h3 := sq_abs (χ x)
    have h4 := sq_abs (fderiv ℝ χ x (e l))
    rw [← h3, ← h4]
    nlinarith only [h1, h2]
  rw [hid]
  simp only [Fin.sum_univ_two] at hF ⊢
  have h0 := hF 0
  have h1 := hF 1
  linarith

end Magnetic
