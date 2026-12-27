module

public import css_gwp.Conservation.Transport
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The vorticity and its flux (Appendix A, Lemma A.3 and Proposition A.4)

## Main statements

* `vorticity_eq` (A.6): `ω(A, φ) = (1 - |φ|²) F₁₂ + 2 Im(\overline{𝐃₁φ} 𝐃₂φ)`.
* `vorticity_flux` (A.8): `∂_t ω` is the divergence of an explicit flux, for every configuration.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Lemma A.3, (A.6), for configurations with classical derivatives along directions `d 0`, `d 1`:
`ω(A, φ) = (1 - |φ|²) F₁₂ + 2 Im(\overline{𝐃₁φ} 𝐃₂φ)`. -/
theorem vorticity_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → E →L[ℝ] ℝ}
    {φ : E → ℂ} {x : E} (hA : ContDiffAt ℝ 1 A x) (hφ : ContDiffAt ℝ 2 φ x) (d : Fin 2 → E) :
    vorticity A d φ x = (1 - ‖φ x‖ ^ 2) * curv A (d 0) (d 1) x +
      2 * (conj (covD A (d 0) φ x) * covD A (d 1) φ x).im := by
  have hA1 : DifferentiableAt ℝ A x := hA.differentiableAt (by norm_num)
  have hfd : ∀ k v, fderiv ℝ (fun y => A y (d k) + current A φ (d k) y) x v =
      fderiv ℝ (fun y => A y (d k)) x v +
        (conj (covD A v φ x) * covD A (d k) φ x +
          conj (φ x) * covD A v (covD A (d k) φ) x).im := fun k v => by
    rw [fderiv_fun_add (differentiableAt_apply_conn hA1 _) (differentiableAt_current hA1 hφ _),
      add_apply, fderiv_current hA1 hφ]
  have hsum : vorticity A d φ x =
      fderiv ℝ (fun y => A y (d 1) + current A φ (d 1) y) x (d 0) -
        fderiv ℝ (fun y => A y (d 0) + current A φ (d 0) y) x (d 1) := by
    simp [vorticity, Fin.sum_univ_two, eps, sub_eq_add_neg]
  have hcomm : covD A (d 0) (covD A (d 1) φ) x =
      covD A (d 1) (covD A (d 0) φ) x - Complex.I * (curv A (d 0) (d 1) x : ℂ) * φ x := by
    linear_combination covD_commutator hA1 hφ (d 0) (d 1)
  have hn : ‖φ x‖ ^ 2 = (φ x).re * (φ x).re + (φ x).im * (φ x).im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hsum, hfd, hfd, hcomm, hn, curv_apply]
  simp only [Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Proposition A.4, (A.8): for every `C²` configuration (solution or not),
`∂_t ω = ε_{jk} ∂^j ((1 - |φ|²) F_t^k + 2 Im(\overline{𝐃_t φ} 𝐃^k φ))`. -/
theorem vorticity_flux {A : HConn} {φ : HPlane → ℂ} {Ω : Set HPlane}
    (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ 2 A Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    ∀ z ∈ Ω, fderiv ℝ (vorticity A ex φ) z es = ∑ j, ∑ k, eps j k *
      fderiv ℝ (fun y => (1 - ‖φ y‖ ^ 2) * curv A es (ex k) y +
        2 * (conj (covD A es φ y) * covD A (ex k) φ y).im) z (ex j) := by
  intro z hz
  have hA2 : ContDiffAt ℝ 2 A z := hA.contDiffAt (hΩ.mem_nhds hz)
  have hA1 : DifferentiableAt ℝ A z := hA2.differentiableAt (by norm_num)
  have hφ2 : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (hΩ.mem_nhds hz)
  have hφ1 : DifferentiableAt ℝ φ z := hφ2.differentiableAt (by norm_num)
  have hD : ∀ v, DifferentiableAt ℝ (covD A v φ) z := fun v => differentiableAt_covD hA1 hφ2 v
  have hF : ∀ u v, DifferentiableAt ℝ (curv A u v) z := fun u v =>
    (contDiffAt_curv (n := 1) hA2 (by norm_num) u v).differentiableAt (by norm_num)
  have hc := differentiableAt_half_one_sub_normSq hφ1
  -- derivatives of expressions of the form `(1 - |φ|²) F + 2 Im(f̄ g)`
  have key : ∀ (F : HPlane → ℝ) (f g : HPlane → ℂ) (w : HPlane), DifferentiableAt ℝ F z →
      DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      fderiv ℝ (fun y => (1 - ‖φ y‖ ^ 2) * F y + 2 * (conj (f y) * g y).im) z w =
        -2 * (conj (φ z) * covD A w φ z).re * F z + (1 - ‖φ z‖ ^ 2) * fderiv ℝ F z w +
          2 * (conj (covD A w f z) * g z + conj (f z) * covD A w g z).im := by
    intro F f g w hF' hf hg
    have h1 := ((hc.hasFDerivAt.fun_mul hF'.hasFDerivAt).const_mul (2 : ℝ)).fun_add
      ((differentiableAt_im_conj_mul hf hg).hasFDerivAt.const_mul (2 : ℝ))
    have he : (fun y => (1 - ‖φ y‖ ^ 2) * F y + 2 * (conj (f y) * g y).im) =
        fun y => 2 * ((1 - ‖φ y‖ ^ 2) / 2 * F y) + 2 * (conj (f y) * g y).im := by
      funext y; ring
    rw [he, h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_im_conj_mul' A hf hg, fderiv_half_one_sub_normSq A hφ1]
    ring
  have hev : vorticity A ex φ =ᶠ[𝓝 z] fun y => (1 - ‖φ y‖ ^ 2) * magField A y +
      2 * (conj (covD A (ex 0) φ y) * covD A (ex 1) φ y).im := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact vorticity_eq ((hA.contDiffAt (hΩ.mem_nhds hy)).of_le (by norm_num))
      (hφ.contDiffAt (hΩ.mem_nhds hy)) ex
  have hsum : ∀ G : Fin 2 → HPlane → ℝ,
      (∑ j, ∑ k, eps j k * fderiv ℝ (G k) z (ex j)) =
        fderiv ℝ (G 1) z (ex 0) - fderiv ℝ (G 0) z (ex 1) := fun G => by
    simp [Fin.sum_univ_two, eps, sub_eq_add_neg]
  have hb : fderiv ℝ (magField A) z es =
      fderiv ℝ (curv A es (ex 1)) z (ex 0) - fderiv ℝ (curv A es (ex 0)) z (ex 1) :=
    bianchi hA2 es (ex 0) (ex 1)
  have hcomm : ∀ j, covD A (ex j) (covD A es φ) z =
      covD A es (covD A (ex j) φ) z + Complex.I * (curv A es (ex j) z : ℂ) * φ z := fun j => by
    linear_combination -covD_commutator hA1 hφ2 es (ex j)
  have hcomm' : covD A (ex 0) (covD A (ex 1) φ) z =
      covD A (ex 1) (covD A (ex 0) φ) z - Complex.I * (magField A z : ℂ) * φ z := by
    have hB : magField A z = curv A (ex 0) (ex 1) z := rfl
    rw [hB]
    linear_combination covD_commutator hA1 hφ2 (ex 0) (ex 1)
  rw [hev.fderiv_eq, hsum (fun k y => (1 - ‖φ y‖ ^ 2) * curv A es (ex k) y +
      2 * (conj (covD A es φ y) * covD A (ex k) φ y).im),
    key (magField A) _ _ es (hF _ _) (hD _) (hD _),
    key _ _ _ _ (hF _ _) (hD _) (hD _), key _ _ _ _ (hF _ _) (hD _) (hD _), hb, hcomm, hcomm,
    hcomm']
  simp only [Complex.add_im, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.neg_re, Complex.neg_im]
  ring

end Magnetic
