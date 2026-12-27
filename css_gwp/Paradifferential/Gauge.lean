module

public import css_gwp.Paradifferential.Defs
import css_gwp.Magnetic.GaugeCovariance
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Gauge covariance of (CSS) and of the dynamic covariant heat equation

Under `(A, φ) ↦ (A + dχ, e^{iχ} φ)` the curvature and the charge current are invariant and the
covariant derivatives of `φ` are multiplied by `e^{iχ}`. Hence (CSS) and (dP) are gauge covariant.

## Main statements

* `SolvesCSS.gauge_covariant`
* `SolvesDP.gauge_covariant`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E → E →L[ℝ] ℝ} {φ : E → ℂ} {χ : E → ℝ} {Ω : Set E} {z : E}

/-- `𝐃̃_v (e^{iχ} Φ) = e^{iχ} 𝐃_v Φ`. -/
private lemma covD_gaugeΦ {Φ : E → ℂ} (hΦ : DifferentiableAt ℝ Φ z)
    (hχ : DifferentiableAt ℝ χ z) (v : E) :
    covD (gaugeA χ A) v (gaugeΦ χ Φ) z = Complex.exp (Complex.I * χ z) * covD A v Φ z := by
  rw [covD_gauge (A := A) hΦ hχ v, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma norm_gaugeΦ (y : E) : ‖gaugeΦ χ φ y‖ = ‖φ y‖ := by
  rw [gaugeΦ, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- The covariant derivatives up to order two transform by the factor `e^{iχ}`. -/
private lemma covD_covD_gaugeΦ (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ 1 A Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) (hχ : ContDiffOn ℝ 2 χ Ω) (hz : z ∈ Ω) (v : E) :
    covD (gaugeA χ A) v (covD (gaugeA χ A) v (gaugeΦ χ φ)) z =
      Complex.exp (Complex.I * χ z) * covD A v (covD A v φ) z := by
  have hA1 : DifferentiableAt ℝ A z :=
    (hA.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
  have hφ2 : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (hΩ.mem_nhds hz)
  have hχ1 : DifferentiableAt ℝ χ z :=
    (hχ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
  have he : covD (gaugeA χ A) v (gaugeΦ χ φ) =ᶠ[𝓝 z] gaugeΦ χ (covD A v φ) := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact covD_gaugeΦ
      ((hφ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num))
      ((hχ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)) v
  rw [covD_congr_of_eventuallyEq he]
  exact covD_gaugeΦ (differentiableAt_covD hA1 hφ2 v) hχ1 v

private lemma curv_gauge_eqOn (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ 1 A Ω)
    (hχ : ContDiffOn ℝ 2 χ Ω) (hz : z ∈ Ω) (v w : E) :
    curv (gaugeA χ A) v w =ᶠ[𝓝 z] curv A v w := by
  filter_upwards [hΩ.mem_nhds hz] with y hy
  exact (curv_gaugeA ((hA.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num))
    (hχ.contDiffAt (hΩ.mem_nhds hy)) v w).symm

end General

/-- (CSS) is gauge covariant. -/
theorem SolvesCSS.gauge_covariant {lam : ℝ} {A : HConn} {φ : HPlane → ℂ} {χ : HPlane → ℝ}
    {Ω : Set HPlane} (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ 1 A Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hχ : ContDiffOn ℝ 2 χ Ω) (h : ∀ z ∈ Ω, SolvesCSS lam A φ z) :
    ∀ z ∈ Ω, SolvesCSS lam (fun w => A w + fderiv ℝ χ w)
      (fun w => Complex.exp (Complex.I * χ w) * φ w) z := by
  intro z hz
  change SolvesCSS lam (gaugeA χ A) (gaugeΦ χ φ) z
  have hφ1 : DifferentiableAt ℝ φ z :=
    (hφ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
  have hχ1 : DifferentiableAt ℝ χ z :=
    (hχ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
  have hc : ∀ v w, curv (gaugeA χ A) v w z = curv A v w z := fun v w =>
    (curv_gauge_eqOn hΩ hA hχ hz v w).self_of_nhds
  have hdc : ∀ v w, fderiv ℝ (curv (gaugeA χ A) v w) z = fderiv ℝ (curv A v w) z := fun v w =>
    (curv_gauge_eqOn hΩ hA hχ hz v w).fderiv_eq
  have hcur : ∀ v, current (gaugeA χ A) (gaugeΦ χ φ) v z = current A φ v z := by
    intro v
    have h1 : conj (Complex.exp (Complex.I * χ z)) * Complex.exp (Complex.I * χ z) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul, neg_add_cancel, Complex.exp_zero]
    rw [current, current, covD_gaugeΦ (A := A) hφ1 hχ1, gaugeΦ, map_mul]
    congr 1
    linear_combination (conj (φ z) * covD A v φ z) * h1
  constructor
  · have h1 := (h z hz).schrodinger
    have h2 : covLap (gaugeA χ A) ex (gaugeΦ χ φ) z =
        Complex.exp (Complex.I * χ z) * covLap A ex φ z := by
      rw [covLap, covLap, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => covD_covD_gaugeΦ hΩ hA hφ hχ hz _
    rw [h2, covD_gaugeΦ (A := A) hφ1 hχ1, norm_gaugeΦ, gaugeΦ]
    linear_combination Complex.exp (Complex.I * χ z) * h1
  · intro j
    simp only [hc, hdc, hcur]
    exact (h z hz).ampere j

/-- The dynamic covariant heat equation is gauge covariant. -/
theorem SolvesDP.gauge_covariant {A : DConn} {φ : DSpace → ℂ} {χ : DSpace → ℝ} {Ω : Set DSpace}
    (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ 1 A Ω) (hφ : ContDiffOn ℝ 2 φ Ω) (hχ : ContDiffOn ℝ 2 χ Ω)
    (h : ∀ z ∈ Ω, SolvesDP A φ z) :
    ∀ z ∈ Ω, SolvesDP (fun w => A w + fderiv ℝ χ w) (fun w => Complex.exp (Complex.I * χ w) * φ w)
      z := by
  intro z hz
  change SolvesDP (gaugeA χ A) (gaugeΦ χ φ) z
  have hφ1 : DifferentiableAt ℝ φ z :=
    (hφ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
  have hχ1 : DifferentiableAt ℝ χ z :=
    (hχ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
  constructor
  · have h1 := (h z hz).scalar
    have h2 : covLap (gaugeA χ A) dx (gaugeΦ χ φ) z =
        Complex.exp (Complex.I * χ z) * covLap A dx φ z := by
      rw [covLap, covLap, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => covD_covD_gaugeΦ hΩ hA hφ hχ hz _
    rw [h2, covD_gaugeΦ (A := A) hφ1 hχ1]
    linear_combination Complex.exp (Complex.I * χ z) * h1
  · intro μ
    have hc : ∀ v w, curv (gaugeA χ A) v w z = curv A v w z := fun v w =>
      (curv_gauge_eqOn hΩ hA hχ hz v w).self_of_nhds
    have hdc : ∀ v w, fderiv ℝ (curv (gaugeA χ A) v w) z = fderiv ℝ (curv A v w) z := fun v w =>
      (curv_gauge_eqOn hΩ hA hχ hz v w).fderiv_eq
    simp only [hc, hdc]
    exact (h z hz).gauge μ

end Magnetic
