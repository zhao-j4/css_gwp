module

public import css_gwp.Picard.Commutator
public import css_gwp.Magnetic.DifferenceIdentities
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The equations for differences of iterates (Lemma C.10)

The difference of two magnetic Schrödinger operators is `schrDiff` plus a first order term. This
gives the equations (C.26) for the difference `ψ - θ` of two iterates and (C.27) for the difference
of their covariant derivatives.
-/

open Set Filter Topology
open scoped ContDiff

public section

namespace Magnetic

/-- `(schrOp a V - schrOp b W) θ = schrDiff a b V W · θ - 2i (a - b)^j ∂_j θ`. -/
theorem schrOp_sub_schrOp {a b : Pot} {V W : HPlane → ℝ} {θ : HPlane → ℂ} {z : HPlane}
    (ha : ∀ k, DifferentiableAt ℝ (a k) z) (hb : ∀ k, DifferentiableAt ℝ (b k) z)
    (hθ : ContDiffAt ℝ 2 θ z) :
    schrOp a V θ z - schrOp b W θ z = schrDiff a b V W z * θ z -
      2 * Complex.I * ∑ j, ((a j z - b j z : ℝ) : ℂ) * fderiv ℝ θ z (ex j) := by
  have hA : DifferentiableAt ℝ (spConn a) z :=
    DifferentiableAt.fun_sum fun k _ => (ha k).smul_const _
  have hB : DifferentiableAt ℝ (spConn b) z :=
    DifferentiableAt.fun_sum fun k _ => (hb k).smul_const _
  have h := covLap_sub_covLap hA hB hθ ex
  have hdiv : ∑ j, fderiv ℝ (fun y => spConn a y (ex j) - spConn b y (ex j)) z (ex j) =
      sdiv a z - sdiv b z := by
    simp only [spConn_ex]
    rw [sdiv_eq_sum_fderiv ha, sdiv_eq_sum_fderiv hb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_fun_sub (ha j) (hb j), sub_apply]
  rw [hdiv] at h
  simp only [spConn_ex, covD_apply (spConn b), Fin.sum_univ_two] at h
  simp only [schrOp, schrDiff, Fin.sum_univ_two]
  push_cast at h ⊢
  linear_combination h + 2 * ((a 0 z - b 0 z : ℂ) * (b 0 z : ℂ) * θ z +
    (a 1 z - b 1 z : ℂ) * (b 1 z : ℂ) * θ z) * Complex.I_mul_I

section Iterates

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf b bdf bcf : Pot} {φ ψ χ θ : HPlane → ℂ}

/-- Lemma C.10, (C.26), for the iterates `(Â, ψ)` of `(a, φ)` and `(B̂, θ)` of `(b, χ)`. -/
theorem diff_schrodinger (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (h' : IterationStep lam T X₀ aI φI b χ bdf bcf θ) : ∀ z ∈ slab T,
    schrOp (hat adf acf) (higgsV lam φ) (fun w => ψ w - θ w) z =
      -schrDiff (hat adf acf) (hat bdf bcf) (higgsV lam φ) (higgsV lam χ) z * θ z +
        2 * Complex.I * ∑ j, ((hat adf acf j z - hat bdf bcf j z : ℝ) : ℂ) *
          fderiv ℝ θ z (ex j) := by
  intro z hz
  have hmem := (isOpen_slab_picard T).mem_nhds hz
  have ha : ∀ k, DifferentiableAt ℝ (hat adf acf k) z := fun k =>
    ((h.contDiffOn_hat k).contDiffAt hmem).differentiableAt (by simp)
  have hb : ∀ k, DifferentiableAt ℝ (hat bdf bcf k) z := fun k =>
    ((h'.contDiffOn_hat k).contDiffAt hmem).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ (spConn (hat adf acf)) z :=
    ((contDiffOn_spConn h.contDiffOn_hat).contDiffAt hmem).differentiableAt (by simp)
  have hψ : ContDiffAt ℝ 2 ψ z :=
    (h.contDiffOn_new.contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  have hθ : ContDiffAt ℝ 2 θ z :=
    (h'.contDiffOn_new.contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  have h1 := schrOp_sub_schrOp (V := higgsV lam φ) (W := higgsV lam χ) ha hb hθ
  rw [h'.iterate.schrodinger z hz, sub_zero] at h1
  rw [schrOp_sub hA hψ hθ, h.iterate.schrodinger z hz, h1]
  ring

/-- Lemma C.10, (C.27); the commutators are made explicit by `iterate_curv` and
`iterate_electric`. -/
theorem diff_schrodinger_covD (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (h' : IterationStep lam T X₀ aI φI b χ bdf bcf θ) (k : Fin 2) : ∀ z ∈ slab T,
    schrOp (hat adf acf) (higgsV lam φ) (fun w => covD (spConn (hat adf acf)) (ex k) ψ w -
        covD (spConn (hat bdf bcf)) (ex k) θ w) z =
      -schrDiff (hat adf acf) (hat bdf bcf) (higgsV lam φ) (higgsV lam χ) z *
          covD (spConn (hat bdf bcf)) (ex k) θ z +
        2 * Complex.I * ∑ j, ((hat adf acf j z - hat bdf bcf j z : ℝ) : ℂ) *
          fderiv ℝ (covD (spConn (hat bdf bcf)) (ex k) θ) z (ex j) +
        (schrComm (hat adf acf) (higgsV lam φ) k ψ z -
          schrComm (hat bdf bcf) (higgsV lam χ) k θ z) := by
  intro z hz
  have hΩ := isOpen_slab_picard T
  have hmem := hΩ.mem_nhds hz
  have ha : ∀ k, DifferentiableAt ℝ (hat adf acf k) z := fun k =>
    ((h.contDiffOn_hat k).contDiffAt hmem).differentiableAt (by simp)
  have hb : ∀ k, DifferentiableAt ℝ (hat bdf bcf k) z := fun k =>
    ((h'.contDiffOn_hat k).contDiffAt hmem).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ (spConn (hat adf acf)) z :=
    ((contDiffOn_spConn h.contDiffOn_hat).contDiffAt hmem).differentiableAt (by simp)
  have hψ : ContDiffAt ℝ 2 (covD (spConn (hat adf acf)) (ex k) ψ) z :=
    ((contDiffOn_covD hΩ (contDiffOn_spConn h.contDiffOn_hat) h.contDiffOn_new
      (ex k)).contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  have hθ : ContDiffAt ℝ 2 (covD (spConn (hat bdf bcf)) (ex k) θ) z :=
    ((contDiffOn_covD hΩ (contDiffOn_spConn h'.contDiffOn_hat) h'.contDiffOn_new
      (ex k)).contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  have h1 := schrOp_sub_schrOp (V := higgsV lam φ) (W := higgsV lam χ) ha hb hθ
  rw [iterate_schrodinger_one h' k z hz] at h1
  rw [schrOp_sub hA hψ hθ, iterate_schrodinger_one h k z hz]
  linear_combination -h1

end Iterates

end Magnetic
