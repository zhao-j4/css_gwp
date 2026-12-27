module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gauge covariance

Under a gauge transformation `(A, Φ) ↦ (Ã, Φ̃) = (A + dχ, e^{iχ} Φ)` the curvature is invariant and
the covariant derivative is covariant.

## Main statements

* `curv_gaugeA`: `F_{vw} = F̃_{vw}`.
* `covD_gauge`: `𝐃_v Φ = e^{-iχ} 𝐃̃_v Φ̃`.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

public section

namespace Magnetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E → E →L[ℝ] ℝ} {Φ : E → ℂ} {χ : E → ℝ} {x : E}

/-- Gauge covariance (1): `F_{vw} = F̃_{vw}`. Paper: Lemma "Gauge covariance", item 1. -/
theorem curv_gaugeA (hA : DifferentiableAt ℝ A x) (hχ : ContDiffAt ℝ 2 χ x) (v w : E) :
    curv A v w x = curv (gaugeA χ A) v w x := by
  have key : ∀ u t : E, fderiv ℝ (fun y => gaugeA χ A y u) x t =
      fderiv ℝ (fun y => A y u) x t + fderiv ℝ (fun y => fderiv ℝ χ y u) x t := by
    intro u t
    have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ χ y u) x :=
      (contDiffAt_fderiv_apply (n := 1) hχ (by norm_num) u).differentiableAt (by norm_num)
    change fderiv ℝ (fun y => A y u + fderiv ℝ χ y u) x t = _
    rw [fderiv_fun_add (differentiableAt_apply_conn hA u) h1, add_apply]
  rw [curv_apply, curv_apply, key, key, fderiv_apply_comm hχ v w]
  ring

/-- Gauge covariance (2): `𝐃_v Φ = e^{-iχ} 𝐃̃_v Φ̃`. Paper: Lemma "Gauge covariance", item 2. -/
theorem covD_gauge (hΦ : DifferentiableAt ℝ Φ x) (hχ : DifferentiableAt ℝ χ x) (v : E) :
    covD A v Φ x =
      Complex.exp (-(Complex.I * (χ x : ℂ))) * covD (gaugeA χ A) v (gaugeΦ χ Φ) x := by
  have h1 : HasFDerivAt (fun y => Complex.I * (χ y : ℂ))
      (Complex.I • Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hχ.hasFDerivAt).const_mul Complex.I
  have h2 : DifferentiableAt ℝ (fun y => Complex.exp (Complex.I * (χ y : ℂ))) x :=
    h1.cexp.differentiableAt
  have h3 : fderiv ℝ (fun y => Complex.exp (Complex.I * (χ y : ℂ))) x v =
      Complex.exp (Complex.I * (χ x : ℂ)) * (Complex.I * ((fderiv ℝ χ x v : ℝ) : ℂ)) := by
    rw [h1.cexp.fderiv]
    simp
  have h4 : covD (gaugeA χ A) v (gaugeΦ χ Φ) x =
      Complex.exp (Complex.I * (χ x : ℂ)) * covD A v Φ x := by
    change covD (gaugeA χ A) v (fun y => Complex.exp (Complex.I * (χ y : ℂ)) * Φ y) x = _
    rw [covD_mul h2 hΦ, h3, covD_apply, covD_apply]
    simp only [gaugeA, add_apply, Complex.ofReal_add]
    ring
  rw [h4, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

end Magnetic
