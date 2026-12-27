module

public import css_gwp.Strichartz.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Section 8: the expansion of the magnetic Laplacian, and time translations

For `𝐃 = ∂ - iA` one has
`Δu = 𝐃^j𝐃_j u + i(∂^jA_j)u + 2i A^j𝐃_j u - (A^jA_j)u`, hence
`(i∂_t + Δ)u = (i𝐃_t + 𝐃^j𝐃_j)u + 2i A^j𝐃_j u + (i∂^jA_j - A_t - A^jA_j)u`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- A spatial covariant derivative in time × space is the planar one on the time slice. -/
theorem paralin_covD_slice (B : HConn) (f : HPlane → ℂ) (t : ℝ) (x : Plane) (j : Fin 2)
    (hf : DifferentiableAt ℝ f (t, x)) :
    covD B (ex j) f (t, x) = covD (sliceA B t) (e j) (sl f t) x := by
  have h : HasFDerivAt (sl f t)
      ((fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  simp only [covD, h.fderiv]
  rfl

/-- The expansion of the magnetic Laplacian on the plane:
`𝐃^j𝐃_j v = Δv - i(∂^ja_j)v - 2i a^j𝐃_j v - (a^ja_j)v`. -/
theorem paralin_covLap_expand (a : Plane → Plane →L[ℝ] ℝ) (v : Plane → ℂ) (ha : ContDiff ℝ ∞ a)
    (hv : ContDiff ℝ ∞ v) (x : Plane) :
    covLap a e v x = lap e v x -
      Complex.I * ((∑ j, fderiv ℝ (fun y => a y (e j)) x (e j) : ℝ) : ℂ) * v x -
      ∑ j, (2 * Complex.I * (a x (e j) : ℂ) * covD a (e j) v x -
        (a x (e j) : ℂ) ^ 2 * v x) := by
  have key : ∀ j : Fin 2, covD a (e j) (covD a (e j) v) x =
      fderiv ℝ (fun y => fderiv ℝ v y (e j)) x (e j) -
        Complex.I * ((fderiv ℝ (fun y => a y (e j)) x (e j) : ℝ) : ℂ) * v x -
        (2 * Complex.I * (a x (e j) : ℂ) * covD a (e j) v x - (a x (e j) : ℂ) ^ 2 * v x) := by
    intro j
    have haj : ContDiff ℝ ∞ fun y => a y (e j) := ha.clm_apply contDiff_const
    have hdv : ContDiff ℝ ∞ fun y => fderiv ℝ v y (e j) :=
      (hv.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have h1 := (hdv.differentiable (by simp) x).hasFDerivAt
    have h2 := (haj.differentiable (by simp) x).hasFDerivAt
    have h3 := (hv.differentiable (by simp) x).hasFDerivAt
    have h4 := (Complex.ofRealCLM.hasFDerivAt.comp x h2).const_mul Complex.I
    have h5 : HasFDerivAt (covD a (e j) v) _ x := h1.sub (h4.mul h3)
    change fderiv ℝ (covD a (e j) v) x (e j) - _ = _
    rw [h5.fderiv]
    simp only [covD, _root_.sub_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, Function.comp_apply]
    linear_combination (-((a x (e j) : ℂ) ^ 2 * v x)) * Complex.I_sq
  simp only [covLap, lap, key, Fin.sum_univ_two]
  push_cast
  ring

/-- The free operator `i∂_t + Δ` on the time slice. -/
theorem paralin_paraOp_zero (u : HPlane → ℂ) (t : ℝ) (x : Plane)
    (hu : ∀ y, ContDiffAt ℝ ∞ u (t, y)) :
    paraOp 0 u (t, x) = Complex.I * fderiv ℝ u (t, x) es + lap e (sl u t) x := by
  have h0 : ∀ (v : HPlane) (f : HPlane → ℂ) (z : HPlane),
      covD (0 : HConn) v f z = fderiv ℝ f z v := fun v f z => by
    simp [covD]
  have hsl : ∀ (f : HPlane → ℂ) (y : Plane) (j : Fin 2), DifferentiableAt ℝ f (t, y) →
      fderiv ℝ f (t, y) (ex j) = fderiv ℝ (sl f t) y (e j) := fun f y j hf => by
    have h := paralin_covD_slice 0 f t y j hf
    rw [h0] at h
    rw [h]
    simp [covD, sliceA]
  have h1 : ∀ (v : HPlane) (f : HPlane → ℂ), covD (0 : HConn) v f = fun z => fderiv ℝ f z v :=
    fun v f => funext (h0 v f)
  simp only [paraOp, covLap, lap, h1]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : DifferentiableAt ℝ (fun w => fderiv ℝ u w (ex j)) (t, x) :=
    (((hu x).fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have e1 : sl (fun w => fderiv ℝ u w (ex j)) t = fun y => fderiv ℝ (sl u t) y (e j) :=
    funext fun y => hsl u y j ((hu y).differentiableAt (by simp))
  rw [hsl _ x j hd, e1]

/-- The equation of `u` written with the free operator:
`(i∂_t + Δ)u = (i𝐃_t + 𝐃^j𝐃_j)u - A_t u + i(∂^jA_j)u + ∑_j (2i A_j𝐃_j u - A_j² u)`.
Here `a` is the spatial part of `B` on the time slice. -/
theorem paralin_expansion (B : HConn) (u : HPlane → ℂ) (t : ℝ) (x : Plane)
    (hu : ∀ y, ContDiffAt ℝ ∞ u (t, y)) (hB : ∀ y, ContDiffAt ℝ ∞ B (t, y)) :
    paraOp 0 u (t, x) = paraOp B u (t, x) +
      ((-(B (t, x) es : ℂ) +
          Complex.I * ((∑ j, fderiv ℝ (fun y => sliceA B t y (e j)) x (e j) : ℝ) : ℂ)) *
          sl u t x +
        ∑ j, (2 * Complex.I * (sliceA B t x (e j) : ℂ) * covD (sliceA B t) (e j) (sl u t) x -
          (sliceA B t x (e j) : ℂ) ^ 2 * sl u t x)) := by
  have hus : ContDiff ℝ ∞ (sl u t) := contDiff_iff_contDiffAt.2 fun y =>
    (hu y).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have has : ContDiff ℝ ∞ (sliceA B t) := contDiff_iff_contDiffAt.2 fun y =>
    ((hB y).comp y (contDiffAt_const.prodMk contDiffAt_id)).clm_comp contDiffAt_const
  have hcov : ∀ j : Fin 2, covD B (ex j) (covD B (ex j) u) (t, x) =
      covD (sliceA B t) (e j) (covD (sliceA B t) (e j) (sl u t)) x := by
    intro j
    have hd : DifferentiableAt ℝ (covD B (ex j) u) (t, x) := by
      have h1 : DifferentiableAt ℝ (fun w => fderiv ℝ u w (ex j)) (t, x) :=
        (((hu x).fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_const _)
      have h2 : DifferentiableAt ℝ (fun w => (B w (ex j) : ℂ)) (t, x) :=
        Complex.ofRealCLM.differentiableAt.comp _
          (((hB x).differentiableAt (by simp)).clm_apply (differentiableAt_const _))
      exact h1.sub ((h2.const_mul _).mul ((hu x).differentiableAt (by simp)))
    have e1 : sl (covD B (ex j) u) t = covD (sliceA B t) (e j) (sl u t) :=
      funext fun y => paralin_covD_slice B u t y j ((hu y).differentiableAt (by simp))
    rw [paralin_covD_slice B _ t x j hd, e1]
  have hL : covLap B ex u (t, x) = covLap (sliceA B t) e (sl u t) x :=
    Finset.sum_congr rfl fun j _ => hcov j
  have hD : covD B es u (t, x) =
      fderiv ℝ u (t, x) es - Complex.I * (B (t, x) es : ℂ) * u (t, x) := rfl
  rw [paralin_paraOp_zero u t x hu]
  simp only [paraOp]
  rw [hL, hD, paralin_covLap_expand _ _ has hus]
  simp only [sl]
  linear_combination (B (t, x) es : ℂ) * u (t, x) * Complex.I_sq

/-- The free operator commutes with time translations. -/
theorem paralin_paraOp_zero_translate (u : HPlane → ℂ) (a : ℝ) (z : HPlane) :
    paraOp 0 (fun w => u (w.1 + a, w.2)) z = paraOp 0 u (z.1 + a, z.2) := by
  have htr : ∀ (f : HPlane → ℂ) (v : HPlane),
      covD (0 : HConn) v (fun w => f (w.1 + a, w.2)) =
        fun w => covD (0 : HConn) v f (w.1 + a, w.2) := by
    intro f v
    funext w
    have e1 : (fun w : HPlane => f (w.1 + a, w.2)) = fun w => f (w + (a, 0)) := by
      funext w
      congr 1
      ext <;> simp
    have e2 : ((w.1 + a, w.2) : HPlane) = w + (a, 0) := by
      ext <;> simp
    simp only [covD, Pi.zero_apply, zero_apply, Complex.ofReal_zero, mul_zero,
      zero_mul, sub_zero]
    rw [e1, e2, fderiv_comp_add_right]
  simp only [paraOp, covLap, htr]

end Magnetic
