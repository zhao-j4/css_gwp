module

public import css_gwp.Caloric.Defs
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.CovariantIdentities
import css_gwp.Magnetic.YangMillsHeatFlow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import css_gwp.Magnetic.ParabolicBochner

/-!
# Covariant equations of motion (Section 3.1)

For a solution of the covariant heat equation `(𝐃_s - 𝐃^ℓ𝐃_ℓ) φ = 0` coupled to the abelian
Yang–Mills heat flow: the equations satisfied by `𝐃φ`, `𝐃𝐃φ`, the charge density
`½(1 - |φ|²)` and the Gauss tension field `G`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

section Equations
variable {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ} {z : HPlane}

private lemma isOpen_slab (S : ℝ) : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ

private lemma slab_nhds (hz : z ∈ slab S) : slab S ∈ 𝓝 z := (isOpen_slab S).mem_nhds hz

/-- `(𝐃_s - 𝐃^ℓ𝐃_ℓ) 𝐃_j φ = -2i F_j^ℓ 𝐃_ℓ φ`. -/
theorem parOp_covD (hA : IsYMHeatFlow S A) (hφ : ContDiffOn ℝ ∞ φ (slab S))
    (h : ∀ z ∈ slab S, parOp A φ z = 0) (hz : z ∈ slab S) (j : Fin 2) :
    parOp A (covD A (ex j) φ) z =
      -2 * Complex.I * ∑ l, (curv A (ex j) (ex l) z : ℂ) * covD A (ex l) φ z := by
  have h0 : covD A (ex j) (parOp A φ) z = 0 := by
    have he : parOp A φ =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [slab_nhds hz] with y hy using h y hy
    rw [covD_congr_of_eventuallyEq he]
    simp [covD_apply]
  have hc := parOp_commutator hA hφ hz j
  rw [h0, zero_sub] at hc
  linear_combination -hc

/-- The equation for the covariant Hessian. -/
theorem parOp_covD_covD (hA : IsYMHeatFlow S A) (hφ : ContDiffOn ℝ ∞ φ (slab S))
    (h : ∀ z ∈ slab S, parOp A φ z = 0) (hz : z ∈ slab S) (i j : Fin 2) :
    parOp A (covD A (ex i) (covD A (ex j) φ)) z =
      -2 * Complex.I * ∑ l, ((curv A (ex i) (ex l) z : ℂ) * covD A (ex l) (covD A (ex j) φ) z +
        (curv A (ex j) (ex l) z : ℂ) * covD A (ex i) (covD A (ex l) φ) z +
        ((fderiv ℝ (curv A (ex j) (ex l)) z (ex i) : ℝ) : ℂ) * covD A (ex l) φ z) := by
  have hU : ∀ l, ContDiffOn ℝ ∞ (covD A (ex l) φ) (slab S) := fun l =>
    contDiffOn_covD (isOpen_slab S) hA.smooth hφ (ex l)
  have hA1 : DifferentiableAt ℝ A z :=
    (hA.smooth.contDiffAt (slab_nhds hz)).differentiableAt (by simp)
  have hF : ∀ l, DifferentiableAt ℝ (curv A (ex j) (ex l)) z := fun l =>
    ((contDiffOn_curv (isOpen_slab S) hA.smooth (ex j) (ex l)).contDiffAt
      (slab_nhds hz)).differentiableAt (by simp)
  have hFc : ∀ l, DifferentiableAt ℝ (fun y => (curv A (ex j) (ex l) y : ℂ)) z := fun l =>
    differentiableAt_ofReal (hF l)
  have hUd : ∀ l, DifferentiableAt ℝ (covD A (ex l) φ) z := fun l =>
    ((hU l).contDiffAt (slab_nhds hz)).differentiableAt (by simp)
  have he : parOp A (covD A (ex j) φ) =ᶠ[𝓝 z] fun y =>
      (-2 * Complex.I) * ∑ l, (curv A (ex j) (ex l) y : ℂ) * covD A (ex l) φ y := by
    filter_upwards [slab_nhds hz] with y hy using parOp_covD hA hφ h hy j
  have hd : ∀ l, DifferentiableAt ℝ
      (fun y => (curv A (ex j) (ex l) y : ℂ) * covD A (ex l) φ y) z := fun l =>
    (hFc l).fun_mul (hUd l)
  have h0 : covD A (ex i) (parOp A (covD A (ex j) φ)) z =
      (-2 * Complex.I) * ∑ l,
        (((fderiv ℝ (curv A (ex j) (ex l)) z (ex i) : ℝ) : ℂ) * covD A (ex l) φ z +
          (curv A (ex j) (ex l) z : ℂ) * covD A (ex i) (covD A (ex l) φ) z) := by
    rw [covD_congr_of_eventuallyEq he, covD_const_mul _ (DifferentiableAt.fun_sum fun l _ => hd l),
      covD_sum _ (fun l _ => hd l)]
    congr 1
    exact Finset.sum_congr rfl fun l _ => covD_ofReal_mul (hF l) (hUd l) _
  have hc := parOp_commutator hA (hU j) hz i
  rw [h0] at hc
  simp only [Fin.sum_univ_two] at hc ⊢
  linear_combination -hc

/-- `(∂_s - Δ) ½(1 - |φ|²) = |𝐃φ|²`. -/
theorem heat_chargeField (hA : ContDiffOn ℝ ∞ A (slab S)) (hφ : ContDiffOn ℝ ∞ φ (slab S))
    (h : ∀ z ∈ slab S, parOp A φ z = 0) (hz : z ∈ slab S) :
    fderiv ℝ (chargeField φ) z es - lap ex (chargeField φ) z =
      ∑ j, ‖covD A (ex j) φ z‖ ^ 2 := by
  have hφd : ∀ y ∈ slab S, DifferentiableAt ℝ φ y := fun y hy =>
    (hφ.contDiffAt (slab_nhds hy)).differentiableAt (by simp)
  have hU : ∀ v, ∀ y ∈ slab S, DifferentiableAt ℝ (covD A v φ) y := fun v y hy =>
    ((contDiffOn_covD (isOpen_slab S) hA hφ v).contDiffAt (slab_nhds hy)).differentiableAt
      (by simp)
  have hq : chargeField φ = fun y => (2 : ℝ)⁻¹ - (2 : ℝ)⁻¹ * (conj (φ y) * φ y).re := by
    funext y
    rw [chargeField, mul_comm (conj (φ y)), Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    ring
  -- the first derivatives
  have hre : ∀ {Φ Ψ : HPlane → ℂ} {y : HPlane}, DifferentiableAt ℝ Φ y →
      DifferentiableAt ℝ Ψ y → DifferentiableAt ℝ (fun w => (conj (Φ w) * Ψ w).re) y :=
    fun {Φ Ψ y} hΦ hΨ => Complex.reCLM.differentiableAt.comp y
      ((Complex.conjCLE.differentiableAt.comp y hΦ).fun_mul hΨ)
  have d1 : ∀ v, ∀ y ∈ slab S, fderiv ℝ (chargeField φ) y v =
      -(conj (φ y) * covD A v φ y).re := by
    intro v y hy
    rw [hq, fderiv_const_sub, neg_apply, fderiv_const_mul (hre (hφd y hy) (hφd y hy)),
      smul_apply, fderiv_re_conj_mul (A := A) (hφd y hy) (hφd y hy), smul_eq_mul]
    have : (conj (covD A v φ y) * φ y).re = (conj (φ y) * covD A v φ y).re := by
      rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
    rw [Complex.add_re, this]
    ring
  -- the second derivatives
  have d2 : ∀ v, fderiv ℝ (fun y => fderiv ℝ (chargeField φ) y v) z v =
      -(‖covD A v φ z‖ ^ 2 + (conj (φ z) * covD A v (covD A v φ) z).re) := by
    intro v
    have he : (fun y => fderiv ℝ (chargeField φ) y v) =ᶠ[𝓝 z]
        fun y => -(conj (φ y) * covD A v φ y).re := by
      filter_upwards [slab_nhds hz] with y hy using d1 v y hy
    rw [he.fderiv_eq, fderiv_fun_neg, neg_apply,
      fderiv_re_conj_mul (A := A) (hφd z hz) (hU v z hz), Complex.add_re,
      mul_comm (conj (covD A v φ z)), Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have he : covD A es φ z = ∑ j, covD A (ex j) (covD A (ex j) φ) z := by
    have := h z hz
    rw [parOp_apply, sub_eq_zero] at this
    exact this
  rw [d1 es z hz, lap, he]
  simp only [d2, Fin.sum_univ_two, mul_add, Complex.add_re]
  ring

/-- `(∂_s - Δ) G = |𝐃φ|²`. -/
theorem heat_gaussField (hA : IsYMHeatFlow S A) (hφ : ContDiffOn ℝ ∞ φ (slab S))
    (h : ∀ z ∈ slab S, parOp A φ z = 0) (hz : z ∈ slab S) :
    fderiv ℝ (gaussField A φ) z es - lap ex (gaussField A φ) z =
      ∑ j, ‖covD A (ex j) φ z‖ ^ 2 := by
  have hc : ContDiffOn ℝ ∞ (chargeField φ) (slab S) := by
    have h1 : ContDiffOn ℝ ∞ (fun y => (1 - ‖φ y‖ ^ 2) / 2) (slab S) :=
      (contDiffOn_const.sub (hφ.norm_sq ℝ)).div_const 2
    exact h1
  have hm : ContDiffOn ℝ ∞ (magField A) (slab S) :=
    contDiffOn_magField (isOpen_slab S) hA.smooth
  have hsub : gaussField A φ = fun y => chargeField φ y - magField A y := rfl
  have d : ∀ {f : HPlane → ℝ}, ContDiffOn ℝ ∞ f (slab S) → ∀ y ∈ slab S,
      DifferentiableAt ℝ f y := fun hf y hy =>
    (hf.contDiffAt (slab_nhds hy)).differentiableAt (by simp)
  have dd : ∀ {f : HPlane → ℝ}, ContDiffOn ℝ ∞ f (slab S) → ∀ v,
      DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z := fun hf v =>
    d (contDiffOn_fderiv_apply (isOpen_slab S) hf v) z hz
  have d1 : ∀ v, ∀ y ∈ slab S, fderiv ℝ (gaussField A φ) y v =
      fderiv ℝ (chargeField φ) y v - fderiv ℝ (magField A) y v := by
    intro v y hy
    rw [hsub, fderiv_fun_sub (d hc y hy) (d hm y hy), sub_apply]
  have d2 : ∀ v, fderiv ℝ (fun y => fderiv ℝ (gaussField A φ) y v) z v =
      fderiv ℝ (fun y => fderiv ℝ (chargeField φ) y v) z v -
        fderiv ℝ (fun y => fderiv ℝ (magField A) y v) z v := by
    intro v
    have he : (fun y => fderiv ℝ (gaussField A φ) y v) =ᶠ[𝓝 z]
        fun y => fderiv ℝ (chargeField φ) y v - fderiv ℝ (magField A) y v := by
      filter_upwards [slab_nhds hz] with y hy using d1 v y hy
    rw [he.fderiv_eq, fderiv_fun_sub (dd hc v) (dd hm v), sub_apply]
  have hC := heat_chargeField hA.smooth hφ h hz
  have hM := magField_heat hA hz
  have hlap : lap ex (gaussField A φ) z =
      lap ex (chargeField φ) z - lap ex (magField A) z := by
    simp only [lap, d2, Finset.sum_sub_distrib]
  rw [d1 es z hz, hlap]
  linear_combination hC - hM

end Equations

end Magnetic
