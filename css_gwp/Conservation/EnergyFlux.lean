module

public import css_gwp.Conservation.Transport
import Mathlib.Analysis.Calculus.FDeriv.Mul
import css_gwp.Magnetic.ParabolicBochner

/-!
# The energy flux identity (Appendix A, Proposition A.2)

The energy density `½(|𝐃φ|² + |F₁₂|² + (lam/4)(1 - |φ|²)²)` of a solution of the
Chern–Simons–Schrödinger equation is the divergence of an explicit flux.

## Main statements

* `energy_flux` (A.4).
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The energy density written with smooth polynomial expressions in `𝐃_j φ`, `F₁₂` and the charge
density. -/
private theorem energyDensity_eq (lam : ℝ) (A : HConn) (φ : HPlane → ℂ) :
    energyDensity lam A ex φ = fun y =>
      ((conj (covD A (ex 0) φ y) * covD A (ex 0) φ y).re +
          (conj (covD A (ex 1) φ y) * covD A (ex 1) φ y).re +
          magField A y * magField A y) * (1 / 2) +
        lam / 2 * ((1 - ‖φ y‖ ^ 2) / 2 * ((1 - ‖φ y‖ ^ 2) / 2)) := by
  funext y
  have key : ∀ w : ℂ, (conj w * w).re = ‖w‖ ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
  have hB : curv A (ex 0) (ex 1) y = magField A y := rfl
  rw [energyDensity, Fin.sum_univ_two, key, key, hB]
  ring

/-- Proposition A.2, (A.4): for a solution of (CSS),
`∂_t ½(|𝐃φ|² + F₁₂² + (lam/4)(1-|φ|²)²)
  = ∂^j Re(\overline{𝐃_t φ} 𝐃_j φ) - ε_{jk} ∂^k (F_{tj} F₁₂)`. -/
theorem energy_flux {lam : ℝ} {A : HConn} {φ : HPlane → ℂ} {Ω : Set HPlane}
    (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ 2 A Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (h : ∀ z ∈ Ω, SolvesCSS lam A φ z) :
    ∀ z ∈ Ω, fderiv ℝ (energyDensity lam A ex φ) z es =
      (∑ j, fderiv ℝ (fun y => (conj (covD A es φ y) * covD A (ex j) φ y).re) z (ex j)) -
        ∑ j, ∑ k, eps j k * fderiv ℝ (fun y => curv A es (ex j) y * magField A y) z (ex k) := by
  intro z hz
  have hA2 : ContDiffAt ℝ 2 A z := hA.contDiffAt (hΩ.mem_nhds hz)
  have hA1 : DifferentiableAt ℝ A z := hA2.differentiableAt (by norm_num)
  have hφ2 : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (hΩ.mem_nhds hz)
  have hφ1 : DifferentiableAt ℝ φ z := hφ2.differentiableAt (by norm_num)
  have hD : ∀ v, DifferentiableAt ℝ (covD A v φ) z := fun v => differentiableAt_covD hA1 hφ2 v
  have hB : DifferentiableAt ℝ (magField A) z :=
    (contDiffAt_curv (n := 1) hA2 (by norm_num) (ex 0) (ex 1)).differentiableAt (by norm_num)
  have hF : ∀ j, DifferentiableAt ℝ (curv A es (ex j)) z := fun j =>
    (contDiffAt_curv (n := 1) hA2 (by norm_num) es (ex j)).differentiableAt (by norm_num)
  have hc := differentiableAt_half_one_sub_normSq hφ1
  -- derivative of the left hand side
  have hN : ∀ j, DifferentiableAt ℝ
      (fun y => (conj (covD A (ex j) φ y) * covD A (ex j) φ y).re) z := fun j =>
    differentiableAt_re_conj_mul (hD _) (hD _)
  have hL : fderiv ℝ (energyDensity lam A ex φ) z es =
      ((conj (covD A es (covD A (ex 0) φ) z) * covD A (ex 0) φ z +
            conj (covD A (ex 0) φ z) * covD A es (covD A (ex 0) φ) z).re +
          (conj (covD A es (covD A (ex 1) φ) z) * covD A (ex 1) φ z +
            conj (covD A (ex 1) φ z) * covD A es (covD A (ex 1) φ) z).re +
          2 * magField A z * fderiv ℝ (magField A) z es) * (1 / 2) +
        lam * ((1 - ‖φ z‖ ^ 2) / 2) * -(conj (φ z) * covD A es φ z).re := by
    have h1 := ((((hN 0).hasFDerivAt.fun_add (hN 1).hasFDerivAt).fun_add
      (hB.hasFDerivAt.fun_mul hB.hasFDerivAt)).mul_const (1 / 2 : ℝ)).fun_add
      ((hc.hasFDerivAt.fun_mul hc.hasFDerivAt).const_mul (lam / 2))
    rw [energyDensity_eq, h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_re_conj_mul (A := A) (hD _) (hD _), fderiv_re_conj_mul (A := A) (hD _) (hD _),
      fderiv_half_one_sub_normSq A hφ1]
    ring
  -- derivative of the right hand side
  have hR : ∀ j, fderiv ℝ (fun y => (conj (covD A es φ y) * covD A (ex j) φ y).re) z (ex j) =
      (conj (covD A (ex j) (covD A es φ) z) * covD A (ex j) φ z +
        conj (covD A es φ z) * covD A (ex j) (covD A (ex j) φ) z).re := fun j =>
    fderiv_re_conj_mul (A := A) (hD _) (hD _) _
  have hFB : ∀ j v, fderiv ℝ (fun y => curv A es (ex j) y * magField A y) z v =
      curv A es (ex j) z * fderiv ℝ (magField A) z v +
        magField A z * fderiv ℝ (curv A es (ex j)) z v := fun j v => by
    rw [fderiv_fun_mul (hF j) hB]
    simp only [add_apply, smul_apply, smul_eq_mul]
  -- the equations
  have hb : fderiv ℝ (magField A) z es =
      fderiv ℝ (curv A es (ex 1)) z (ex 0) - fderiv ℝ (curv A es (ex 0)) z (ex 1) :=
    bianchi hA2 es (ex 0) (ex 1)
  have hB0 : fderiv ℝ (magField A) z (ex 0) =
      -current A φ (ex 1) z - curv A es (ex 0) z := by
    linear_combination (h z hz).curv_es_zero
  have hB1 : fderiv ℝ (magField A) z (ex 1) =
      current A φ (ex 0) z - curv A es (ex 1) z := by
    linear_combination (h z hz).curv_es_one
  have hcomm : ∀ j, covD A es (covD A (ex j) φ) z =
      covD A (ex j) (covD A es φ) z - Complex.I * (curv A es (ex j) z : ℂ) * φ z := fun j => by
    linear_combination covD_commutator hA1 hφ2 es (ex j)
  have hlap : covD A (ex 0) (covD A (ex 0) φ) z = -Complex.I * covD A es φ z -
      ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * φ z - covD A (ex 1) (covD A (ex 1) φ) z := by
    have := (h z hz).schrodinger
    rw [covLap, Fin.sum_univ_two] at this
    linear_combination this
  have hsum : (∑ j, ∑ k, eps j k *
        fderiv ℝ (fun y => curv A es (ex j) y * magField A y) z (ex k)) =
      fderiv ℝ (fun y => curv A es (ex 0) y * magField A y) z (ex 1) -
        fderiv ℝ (fun y => curv A es (ex 1) y * magField A y) z (ex 0) := by
    simp [Fin.sum_univ_two, eps, sub_eq_add_neg]
  rw [hL, hsum, Fin.sum_univ_two, hR, hR, hFB, hFB, hb, hB0, hB1, hcomm, hcomm, hlap]
  simp only [current, Complex.add_re, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, map_sub,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

end Magnetic
