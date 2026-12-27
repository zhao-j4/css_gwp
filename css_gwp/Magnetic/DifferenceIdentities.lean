module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Difference identities

Exact formulas for `δ(𝐃_v Φ) = 𝐃_v Φ - 𝐃'_v Φ'` and `δ(𝐃^ℓ𝐃_ℓ Φ) = 𝐃^ℓ𝐃_ℓ Φ - 𝐃'^ℓ𝐃'_ℓ Φ'`, where
`𝐃 = ∇ - iA` and `𝐃' = ∇ - iA'`.

## Main statements

* `diff_covD_commutator`, `diff_covLap_commutator`: the commutators of `δ` with `𝐃_v`, `𝐃^ℓ𝐃_ℓ`.
* `diff_covD`: `δ𝐃 = ∇δ + δA + Aδ`.
* `diff_covLap_symm`: the symmetrised formula.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A A' : E → E →L[ℝ] ℝ} {Φ Φ' : E → ℂ} {x : E}

/-- `[δ, 𝐃_v] = δA_v` (paper: `eq:commute-diff`): exactly,
`δ(𝐃_v Φ) - 𝐃_v(δΦ) = -i δA_v Φ'`. -/
theorem diff_covD_commutator (hΦ : DifferentiableAt ℝ Φ x) (hΦ' : DifferentiableAt ℝ Φ' x) (v : E) :
    (covD A v Φ x - covD A' v Φ' x) - covD A v (fun y => Φ y - Φ' y) x =
      -Complex.I * ((A x v - A' x v : ℝ) : ℂ) * Φ' x := by
  rw [covD_sub hΦ hΦ', covD_apply A v Φ' x, covD_apply A' v Φ' x]
  push_cast
  ring

/-- One term of `(𝐃^ℓ𝐃_ℓ - 𝐃'^ℓ𝐃'_ℓ) Φ`. -/
private theorem covD_covD_sub (hA : DifferentiableAt ℝ A x) (hA' : DifferentiableAt ℝ A' x)
    (hΦ : ContDiffAt ℝ 2 Φ x) (w : E) :
    covD A w (covD A w Φ) x - covD A' w (covD A' w Φ) x =
      -2 * Complex.I * (((A x w - A' x w : ℝ) : ℂ) * covD A' w Φ x)
        - Complex.I * ((fderiv ℝ (fun y => A y w - A' y w) x w : ℝ) : ℂ) * Φ x
        - (((A x w - A' x w) ^ 2 : ℝ) : ℂ) * Φ x := by
  rw [covD_covD hA hΦ, covD_covD hA' hΦ, covD_apply,
    fderiv_fun_sub (differentiableAt_apply_conn hA w) (differentiableAt_apply_conn hA' w),
    sub_apply]
  push_cast
  linear_combination ((A x w : ℂ) - (A' x w : ℂ)) ^ 2 * Φ x * Complex.I_sq

/-- `(𝐃^ℓ𝐃_ℓ - 𝐃'^ℓ𝐃'_ℓ) Φ = -2i δA^ℓ 𝐃'_ℓ Φ - i (∂^ℓ δA_ℓ) Φ - |δA|² Φ`. -/
theorem covLap_sub_covLap {ι : Type*} [Fintype ι] (hA : DifferentiableAt ℝ A x)
    (hA' : DifferentiableAt ℝ A' x) (hΦ : ContDiffAt ℝ 2 Φ x) (d : ι → E) :
    covLap A d Φ x - covLap A' d Φ x =
      -2 * Complex.I * ∑ j, ((A x (d j) - A' x (d j) : ℝ) : ℂ) * covD A' (d j) Φ x
        - Complex.I * ((∑ j, fderiv ℝ (fun y => A y (d j) - A' y (d j)) x (d j) : ℝ) : ℂ) * Φ x
        - ((∑ j, (A x (d j) - A' x (d j)) ^ 2 : ℝ) : ℂ) * Φ x := by
  rw [covLap, covLap, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => covD_covD_sub hA hA' hΦ (d j)

/-- `[δ, 𝐃^ℓ𝐃_ℓ] = δA·𝐃 + ∂^ℓδA_ℓ + δA·δA` (paper: `eq:commute-diff-laplace`): exactly,
`δ(𝐃^ℓ𝐃_ℓ Φ) - 𝐃^ℓ𝐃_ℓ(δΦ) = -2i δA^ℓ 𝐃'_ℓ Φ' - i (∂^ℓ δA_ℓ) Φ' - |δA|² Φ'`. -/
theorem diff_covLap_commutator {ι : Type*} [Fintype ι] (hA : DifferentiableAt ℝ A x)
    (hA' : DifferentiableAt ℝ A' x) (hΦ : ContDiffAt ℝ 2 Φ x) (hΦ' : ContDiffAt ℝ 2 Φ' x)
    (d : ι → E) :
    (covLap A d Φ x - covLap A' d Φ' x) - covLap A d (fun y => Φ y - Φ' y) x =
      -2 * Complex.I * ∑ j, ((A x (d j) - A' x (d j) : ℝ) : ℂ) * covD A' (d j) Φ' x
        - Complex.I * ((∑ j, fderiv ℝ (fun y => A y (d j) - A' y (d j)) x (d j) : ℝ) : ℂ) * Φ' x
        - ((∑ j, (A x (d j) - A' x (d j)) ^ 2 : ℝ) : ℂ) * Φ' x := by
  rw [← covLap_sub_covLap hA hA' hΦ' d, covLap_sub hA hΦ hΦ' d]
  ring

/-- `δ𝐃 = ∇δ + δA + Aδ` (paper: `eq:diff-magn`): exactly, `δ(𝐃_v Φ) = ∂_v δΦ - i δA_v Φ' - i A_v δΦ`. -/
theorem diff_covD (hΦ : DifferentiableAt ℝ Φ x) (hΦ' : DifferentiableAt ℝ Φ' x) (v : E) :
    covD A v Φ x - covD A' v Φ' x =
      fderiv ℝ (fun y => Φ y - Φ' y) x v - Complex.I * ((A x v - A' x v : ℝ) : ℂ) * Φ' x
        - Complex.I * (A x v : ℂ) * (Φ x - Φ' x) := by
  rw [covD_apply, covD_apply, fderiv_fun_sub hΦ hΦ', sub_apply]
  push_cast
  ring

/-- Symmetrised formula (paper: remark after the difference identities), with the term `½(𝐃² + 𝐃'²)(Φ - Φ')` that the remark omits. -/
theorem diff_covLap_symm {ι : Type*} [Fintype ι] (hA : DifferentiableAt ℝ A x)
    (hA' : DifferentiableAt ℝ A' x) (hΦ : ContDiffAt ℝ 2 Φ x) (hΦ' : ContDiffAt ℝ 2 Φ' x)
    (d : ι → E) :
    covLap A d Φ x - covLap A' d Φ' x =
      1 / 2 * (covLap A d (fun y => Φ y - Φ' y) x + covLap A' d (fun y => Φ y - Φ' y) x)
        - Complex.I / 2 * ∑ j, ((A x (d j) - A' x (d j) : ℝ) : ℂ) *
            (covD A (d j) (fun y => Φ y + Φ' y) x + covD A' (d j) (fun y => Φ y + Φ' y) x)
        - Complex.I / 2 * ((∑ j, fderiv ℝ (fun y => A y (d j) - A' y (d j)) x (d j) : ℝ) : ℂ) *
            (Φ x + Φ' x) := by
  have hΦ1 : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by norm_num)
  have hΦ1' : DifferentiableAt ℝ Φ' x := hΦ'.differentiableAt (by norm_num)
  rw [covLap_sub hA hΦ hΦ', covLap_sub hA' hΦ hΦ']
  simp only [covLap]
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covD_covD hA hΦ, covD_covD hA hΦ', covD_covD hA' hΦ, covD_covD hA' hΦ',
    covD_add hΦ1 hΦ1', covD_add hΦ1 hΦ1',
    fderiv_fun_sub (differentiableAt_apply_conn hA _) (differentiableAt_apply_conn hA' _),
    sub_apply]
  simp only [covD_apply]
  push_cast
  ring

end Magnetic
