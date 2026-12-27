module

public import css_gwp.Conservation.Defs
public import css_gwp.Magnetic.CovariantIdentities
import Mathlib.Analysis.Calculus.FDeriv.Mul
import css_gwp.Magnetic.ParabolicBochner

/-!
# Transport identities (Appendix A, Proposition A.1)

For a solution of the Chern–Simons–Schrödinger equation the magnetic field `F₁₂` and the charge
density `½(1 - |φ|²)` are transported by the same charge current `J_j = Im(φ̄ 𝐃_j φ)`, so that the
Gauss tension field is independent of time.

## Main statements

* `transport_magField` (A.1), `transport_charge` (A.2), `transport_gauss` (A.3).
* Derivatives of `Re(f̄ g)`, `Im(f̄ g)`, `½(1 - |φ|²)` in covariant form.
* `SolvesCSS.curv_es_zero`, `SolvesCSS.curv_es_one`: the two components of the Ampère law.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E → E →L[ℝ] ℝ} {f g φ : E → ℂ} {x : E}

/-- The function `f̄ g` is differentiable where `f` and `g` are. -/
theorem differentiableAt_conj_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => conj (f y) * g y) x :=
  ((Complex.conjCLE.differentiableAt (x := f x)).comp x hf).mul hg

/-- `Re(f̄ g)` is differentiable where `f` and `g` are. -/
theorem differentiableAt_re_conj_mul (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y => (conj (f y) * g y).re) x :=
  (Complex.reCLM.differentiableAt).comp x (differentiableAt_conj_mul hf hg)

/-- `Im(f̄ g)` is differentiable where `f` and `g` are. -/
theorem differentiableAt_im_conj_mul (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y => (conj (f y) * g y).im) x :=
  (Complex.imCLM.differentiableAt).comp x (differentiableAt_conj_mul hf hg)

/-- `∂_v Im(f̄ g) = Im(\overline{𝐃_v f} g + f̄ 𝐃_v g)`. -/
theorem fderiv_im_conj_mul' (A : E → E →L[ℝ] ℝ) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => (conj (f y) * g y).im) x v =
      (conj (covD A v f x) * g x + conj (f x) * covD A v g x).im := by
  have h := (Complex.imCLM.hasFDerivAt).comp x (differentiableAt_conj_mul hf hg).hasFDerivAt
  rw [show (fun y => (conj (f y) * g y).im) = Complex.imCLM ∘ (fun y => conj (f y) * g y)
    from rfl, h.fderiv, ContinuousLinearMap.comp_apply, covD_product_rule hf hg,
    Complex.imCLM_apply]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- `½(1 - |φ|²) = ½(1 - Re(φ̄ φ))`. -/
private theorem half_one_sub_normSq_eq (φ : E → ℂ) :
    (fun y => (1 - ‖φ y‖ ^ 2) / 2) = fun y => (1 - (conj (φ y) * φ y).re) * (1 / 2) := by
  funext y
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The charge density `½(1 - |φ|²)` is differentiable where `φ` is. -/
theorem differentiableAt_half_one_sub_normSq (hφ : DifferentiableAt ℝ φ x) :
    DifferentiableAt ℝ (fun y => (1 - ‖φ y‖ ^ 2) / 2) x := by
  rw [half_one_sub_normSq_eq]
  exact ((differentiableAt_re_conj_mul hφ hφ).const_sub 1).mul_const _

/-- `∂_v ½(1 - |φ|²) = -Re(φ̄ 𝐃_v φ)`. -/
theorem fderiv_half_one_sub_normSq (A : E → E →L[ℝ] ℝ) (hφ : DifferentiableAt ℝ φ x) (v : E) :
    fderiv ℝ (fun y => (1 - ‖φ y‖ ^ 2) / 2) x v = -(conj (φ x) * covD A v φ x).re := by
  rw [half_one_sub_normSq_eq,
    fderiv_mul_const ((differentiableAt_re_conj_mul hφ hφ).const_sub 1), fderiv_const_sub,
    smul_apply, neg_apply, fderiv_re_conj_mul (A := A) hφ hφ]
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The charge current `Im(φ̄ 𝐃_v φ)` is differentiable for `C¹` potentials and `C²` fields. -/
theorem differentiableAt_current (hA : DifferentiableAt ℝ A x) (hφ : ContDiffAt ℝ 2 φ x) (v : E) :
    DifferentiableAt ℝ (current A φ v) x :=
  differentiableAt_im_conj_mul (hφ.differentiableAt (by norm_num)) (differentiableAt_covD hA hφ v)

/-- `∂_w J_v = Im(\overline{𝐃_w φ} 𝐃_v φ + φ̄ 𝐃_w 𝐃_v φ)`. -/
theorem fderiv_current (hA : DifferentiableAt ℝ A x) (hφ : ContDiffAt ℝ 2 φ x) (v w : E) :
    fderiv ℝ (current A φ v) x w =
      (conj (covD A w φ x) * covD A v φ x + conj (φ x) * covD A w (covD A v φ) x).im :=
  fderiv_im_conj_mul' A (hφ.differentiableAt (by norm_num)) (differentiableAt_covD hA hφ v) w

end General

/-! ### The Ampère law in components -/

variable {lam : ℝ} {A : HConn} {φ : HPlane → ℂ} {z : HPlane} {Ω : Set HPlane}

/-- The Ampère law for `j = 1`: `F_{t1} = -J₂ - ∂₁F₁₂`. -/
theorem SolvesCSS.curv_es_zero (h : SolvesCSS lam A φ z) :
    curv A es (ex 0) z = -current A φ (ex 1) z - fderiv ℝ (magField A) z (ex 0) := by
  have h0 := h.ampere 0
  have h01 : curv A (ex 0) (ex 1) = magField A := rfl
  simp [Fin.sum_univ_two, eps, h01] at h0
  rw [h0]; ring

/-- The Ampère law for `j = 2`: `F_{t2} = J₁ - ∂₂F₁₂`. -/
theorem SolvesCSS.curv_es_one (h : SolvesCSS lam A φ z) :
    curv A es (ex 1) z = current A φ (ex 0) z - fderiv ℝ (magField A) z (ex 1) := by
  have h1 := h.ampere 1
  have h10 : curv A (ex 1) (ex 0) = fun y => -magField A y :=
    curv_antisymm A (ex 1) (ex 0)
  simp [Fin.sum_univ_two, eps, h10] at h1
  rw [h1]; ring

/-! ### Proposition A.1 -/

/-- Proposition A.1, (A.1): `∂_t F₁₂ = ∂^j Im(φ̄ 𝐃_j φ)`. -/
theorem transport_magField {lam : ℝ} {A : HConn} {φ : HPlane → ℂ} {Ω : Set HPlane}
    (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ 3 A Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (h : ∀ z ∈ Ω, SolvesCSS lam A φ z) :
    ∀ z ∈ Ω, fderiv ℝ (magField A) z es = ∑ j, fderiv ℝ (current A φ (ex j)) z (ex j) := by
  intro z hz
  have hA3 : ContDiffAt ℝ 3 A z := hA.contDiffAt (hΩ.mem_nhds hz)
  have hA1 : DifferentiableAt ℝ A z := hA3.differentiableAt (by norm_num)
  have hφ2 : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (hΩ.mem_nhds hz)
  have hB : ContDiffAt ℝ 2 (magField A) z :=
    contDiffAt_curv (n := 2) hA3 (by norm_num) (ex 0) (ex 1)
  have hdB : ∀ v, DifferentiableAt ℝ (fun y => fderiv ℝ (magField A) y v) z := fun v =>
    (contDiffAt_fderiv_apply (n := 1) hB (by norm_num) v).differentiableAt (by norm_num)
  have hJ : ∀ k, DifferentiableAt ℝ (current A φ (ex k)) z := fun k =>
    differentiableAt_current hA1 hφ2 _
  have e0 : curv A es (ex 0) =ᶠ[𝓝 z]
      fun y => -current A φ (ex 1) y - fderiv ℝ (magField A) y (ex 0) := by
    filter_upwards [hΩ.mem_nhds hz] with y hy using (h y hy).curv_es_zero
  have e1 : curv A es (ex 1) =ᶠ[𝓝 z]
      fun y => current A φ (ex 0) y - fderiv ℝ (magField A) y (ex 1) := by
    filter_upwards [hΩ.mem_nhds hz] with y hy using (h y hy).curv_es_one
  have hb : fderiv ℝ (magField A) z es =
      fderiv ℝ (curv A es (ex 1)) z (ex 0) - fderiv ℝ (curv A es (ex 0)) z (ex 1) :=
    bianchi (hA3.of_le (by norm_num)) es (ex 0) (ex 1)
  rw [hb, e0.fderiv_eq, e1.fderiv_eq, fderiv_fun_sub (hJ 0) (hdB _),
    fderiv_fun_sub (hJ 1).fun_neg (hdB _), fderiv_fun_neg, Fin.sum_univ_two]
  simp only [sub_apply, neg_apply]
  rw [fderiv_apply_comm hB (ex 0) (ex 1)]
  ring

/-- Proposition A.1, (A.2): `∂_t ½(1 - |φ|²) = ∂^j Im(φ̄ 𝐃_j φ)`. -/
theorem transport_charge {lam : ℝ} {A : HConn} {φ : HPlane → ℂ} {Ω : Set HPlane}
    (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ 1 A Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (h : ∀ z ∈ Ω, Complex.I * covD A es φ z + covLap A ex φ z +
      ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * φ z = 0) :
    ∀ z ∈ Ω, fderiv ℝ (chargeField φ) z es = ∑ j, fderiv ℝ (current A φ (ex j)) z (ex j) := by
  intro z hz
  have hA1 : DifferentiableAt ℝ A z :=
    (hA.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
  have hφ2 : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (hΩ.mem_nhds hz)
  have heq := h z hz
  have hD : covD A es φ z = Complex.I * (covLap A ex φ z +
      ((lam / 2 * (1 - ‖φ z‖ ^ 2) : ℝ) : ℂ) * φ z) := by
    linear_combination (-Complex.I) * heq + (covD A es φ z) * Complex.I_mul_I
  rw [show chargeField φ = fun y => (1 - ‖φ y‖ ^ 2) / 2 from rfl,
    fderiv_half_one_sub_normSq A (hφ2.differentiableAt (by norm_num)), hD]
  simp only [fderiv_current hA1 hφ2, covLap, Fin.sum_univ_two, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Proposition A.1, (A.3): the Gauss tension field of a solution does not depend on time,
`∂_t G = 0`. -/
theorem transport_gauss {lam : ℝ} {A : HConn} {φ : HPlane → ℂ} {Ω : Set HPlane}
    (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ 3 A Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (h : ∀ z ∈ Ω, SolvesCSS lam A φ z) : ∀ z ∈ Ω, fderiv ℝ (gaussField A φ) z es = 0 := by
  intro z hz
  have hA3 : ContDiffAt ℝ 3 A z := hA.contDiffAt (hΩ.mem_nhds hz)
  have hφ2 : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (hΩ.mem_nhds hz)
  have hB : DifferentiableAt ℝ (magField A) z :=
    (contDiffAt_curv (n := 2) hA3 (by norm_num) (ex 0) (ex 1)).differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (chargeField φ) z :=
    differentiableAt_half_one_sub_normSq (hφ2.differentiableAt (by norm_num))
  rw [show gaussField A φ = fun y => chargeField φ y - magField A y from rfl,
    fderiv_fun_sub hc hB, sub_apply,
    transport_charge hΩ (hA.of_le (by norm_num)) hφ (fun y hy => (h y hy).schrodinger) z hz,
    transport_magField hΩ hA hφ h z hz, sub_self]

end Magnetic
