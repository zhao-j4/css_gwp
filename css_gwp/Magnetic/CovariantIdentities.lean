module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Covariant calculus identities

## Main statements

* `covD_commutator`: `[𝐃_v, 𝐃_w] Φ = -i F_{vw} Φ`.
* `bianchi`: `∂_u F_{vw} = ∂_v F_{uw} - ∂_w F_{uv}`.
* `covLap_commutator`: `[𝐃_v, 𝐃^j 𝐃_j] Φ = -2i F_v^j 𝐃_j Φ - i ∂^j F_{vj} Φ`.
* `covD_product_rule`: `∂_v (Φ̄ Ψ) = \overline{𝐃_v Φ} Ψ + Φ̄ 𝐃_v Ψ`.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E → E →L[ℝ] ℝ} {Φ Ψ : E → ℂ} {x : E}

/-- Commutator identity (paper: `eq:commute`): `[𝐃_v, 𝐃_w] Φ = -i F_{vw} Φ`. -/
theorem covD_commutator (hA : DifferentiableAt ℝ A x) (hΦ : ContDiffAt ℝ 2 Φ x) (v w : E) :
    covD A v (covD A w Φ) x - covD A w (covD A v Φ) x = -Complex.I * (curv A v w x : ℂ) * Φ x := by
  rw [covD_covD hA hΦ, covD_covD hA hΦ, fderiv_apply_comm hΦ v w, curv_apply]
  push_cast
  ring

/-- Bianchi identity (paper: `eq:bianchi`): `∂_u F_{vw} = ∂_v F_{uw} - ∂_w F_{uv}`. -/
theorem bianchi (hA : ContDiffAt ℝ 2 A x) (u v w : E) :
    fderiv ℝ (curv A v w) x u = fderiv ℝ (curv A u w) x v - fderiv ℝ (curv A u v) x w := by
  have key : ∀ t a b : E, fderiv ℝ (curv A a b) x t =
      fderiv ℝ (fun y => fderiv ℝ (fun y => A y b) y a) x t
        - fderiv ℝ (fun y => fderiv ℝ (fun y => A y a) y b) x t := by
    intro t a b
    have d : ∀ p q : E, DifferentiableAt ℝ (fun y => fderiv ℝ (fun y => A y p) y q) x :=
      fun p q => (contDiffAt_fderiv_apply (n := 1) (contDiffAt_apply_conn hA p) (by norm_num)
        q).differentiableAt (by norm_num)
    change fderiv ℝ (fun y => fderiv ℝ (fun y => A y b) y a - fderiv ℝ (fun y => A y a) y b) x t = _
    rw [fderiv_fun_sub (d b a) (d a b), sub_apply]
  have s : ∀ p a b : E, fderiv ℝ (fun y => fderiv ℝ (fun y => A y p) y a) x b =
      fderiv ℝ (fun y => fderiv ℝ (fun y => A y p) y b) x a := fun p a b =>
    fderiv_apply_comm (contDiffAt_apply_conn hA p) b a
  rw [key, key, key]
  linarith only [s w u v, s v u w, s u v w]

/-- One term of the commutator of `𝐃_v` with the covariant Laplacian. -/
private theorem covLap_commutator_term (hA : ContDiffAt ℝ 2 A x) (hΦ : ContDiffAt ℝ 3 Φ x)
    (v w : E) :
    covD A v (covD A w (covD A w Φ)) x - covD A w (covD A w (covD A v Φ)) x =
      -2 * Complex.I * (curv A v w x : ℂ) * covD A w Φ x
        - Complex.I * ((fderiv ℝ (curv A v w) x w : ℝ) : ℂ) * Φ x := by
  have hA1 : DifferentiableAt ℝ A x := hA.differentiableAt (by norm_num)
  have hΦ1 : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by norm_num)
  have cd : ∀ u, ContDiffAt ℝ 2 (covD A u Φ) x := fun u => contDiffAt_covD hA hΦ (by norm_num) u
  have F1 : DifferentiableAt ℝ (curv A v w) x :=
    (contDiffAt_curv (n := 1) hA (by norm_num) v w).differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (fun y => (curv A v w y : ℂ) * Φ y) x :=
    (differentiableAt_ofReal F1).fun_mul hΦ1
  have s1 := covD_commutator hA1 (cd w) v w
  have s2 : covD A v (covD A w Φ) =ᶠ[𝓝 x]
      fun y => covD A w (covD A v Φ) y - Complex.I * ((curv A v w y : ℂ) * Φ y) := by
    filter_upwards [hA.eventually (by simp), hΦ.eventually (by simp)] with y h1 h2
    have := covD_commutator (h1.differentiableAt (by norm_num)) (h2.of_le (by norm_num)) v w
    linear_combination this
  have s3 : covD A w (covD A v (covD A w Φ)) x = covD A w (covD A w (covD A v Φ)) x
      - Complex.I * (((fderiv ℝ (curv A v w) x w : ℝ) : ℂ) * Φ x
        + (curv A v w x : ℂ) * covD A w Φ x) := by
    rw [covD_congr_of_eventuallyEq s2, covD_sub (differentiableAt_covD hA1 (cd v) w)
      (hc.const_mul Complex.I), covD_const_mul _ hc, covD_ofReal_mul F1 hΦ1]
  linear_combination s1 + s3

/-- Commutator with the covariant Laplacian (paper: `eq:laplace-commute`):
`[𝐃_v, 𝐃^j 𝐃_j] Φ = -2i F_v^j 𝐃_j Φ - i (∂^j F_{vj}) Φ`. -/
theorem covLap_commutator {ι : Type*} [Fintype ι] (hA : ContDiffAt ℝ 2 A x)
    (hΦ : ContDiffAt ℝ 3 Φ x) (d : ι → E) (v : E) :
    covD A v (covLap A d Φ) x - covLap A d (covD A v Φ) x =
      -2 * Complex.I * ∑ j, (curv A v (d j) x : ℂ) * covD A (d j) Φ x
        - Complex.I * ((∑ j, fderiv ℝ (curv A v (d j)) x (d j) : ℝ) : ℂ) * Φ x := by
  have hA1 : DifferentiableAt ℝ A x := hA.differentiableAt (by norm_num)
  have h1 : covD A v (covLap A d Φ) x = ∑ j, covD A v (covD A (d j) (covD A (d j) Φ)) x :=
    covD_sum _ (fun j _ => differentiableAt_covD hA1 (contDiffAt_covD hA hΦ (by norm_num) _) _) v
  rw [h1, covLap, ← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covLap_commutator_term hA hΦ]
  ring

/-- Covariant product rule (paper: `eq:product`):
`∂_v (Φ̄ Ψ) = \overline{𝐃_v Φ} Ψ + Φ̄ 𝐃_v Ψ`. -/
theorem covD_product_rule (hΦ : DifferentiableAt ℝ Φ x) (hΨ : DifferentiableAt ℝ Ψ x) (v : E) :
    fderiv ℝ (fun y => conj (Φ y) * Ψ y) x v =
      conj (covD A v Φ x) * Ψ x + conj (Φ x) * covD A v Ψ x := by
  have hc : HasFDerivAt (fun y => conj (Φ y))
      ((Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ Φ x)) x :=
    (Complex.conjCLE.hasFDerivAt (x := Φ x)).comp x hΦ.hasFDerivAt
  rw [fderiv_fun_mul hc.differentiableAt hΨ, hc.fderiv]
  simp only [covD_apply, add_apply, smul_apply, smul_eq_mul, map_sub, map_mul, Complex.conj_I,
    Complex.conj_ofReal, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply]
  ring

end Magnetic
