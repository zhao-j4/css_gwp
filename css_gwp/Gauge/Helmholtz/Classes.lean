module

public import css_gwp.Picard.Defs
public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import css_gwp.Configurations.ConnSmooth.Sobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Section 7, auxiliary facts on `H^∞` and on the weak divergence and curl

`H^∞(ℝ²) ⊂ L⁴`, and the weak and pointwise forms of the divergence and the curl of a smooth
field agree.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `H^∞(ℝ²) ⊂ L⁴(ℝ²)`. -/
theorem Hinf.memLp_four_of_sobolev {f : Plane → ℝ} (hf : Hinf f) : MemLp f 4 volume := by
  obtain ⟨C, hC⟩ := eLpNorm_four_le_of_weak
  refine (hC f (fun j x => fderiv ℝ f x (e j)) (hf.2 []) (fun j => hf.2 [j]) fun j => ?_).1
  exact hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
    (hf.1.of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)

/-- Integration by parts against a test function, for a `C¹` function. -/
theorem integral_fderiv_mul_of_contDiff {f η : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (v : Plane) :
    ∫ x, fderiv ℝ η x v * f x = -∫ x, η x * fderiv ℝ f x v := by
  have h := (hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ hf.contDiffOn v).2.2 η hη hc
    (subset_univ _)
  simpa only [smul_eq_mul] using h

/-- A continuous function which is orthogonal to all test functions vanishes. -/
theorem eq_zero_of_integral_mul_test {g : Plane → ℝ} (hg : Continuous g)
    (h : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → ∫ x, η x * g x = 0) :
    ∀ x, g x = 0 := by
  have h0 : ∀ᵐ x ∂(volume : Measure Plane), g x = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable
      fun η hη hc => by simpa only [smul_eq_mul] using h η hη hc
  exact fun x => congrFun ((hg.ae_eq_iff_eq volume continuous_const).1 h0) x

private lemma integrable_test_mul {η g : Plane → ℝ} (hη : Continuous η)
    (hc : HasCompactSupport η) (hg : Continuous g) : Integrable fun x => η x * g x :=
  (hη.mul hg).integrable_of_hasCompactSupport (hc.mul_right)

private lemma continuous_dir {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (v : Plane) :
    Continuous fun x => fderiv ℝ f x v :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The classical curl of a `C¹` field satisfies the weak identity. -/
theorem integral_curl_of_contDiff {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ 1 (a k))
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∫ x, (fderiv ℝ η x (e 0) * a 1 x - fderiv ℝ η x (e 1) * a 0 x) =
      -∫ x, η x * (fderiv ℝ (a 1) x (e 0) - fderiv ℝ (a 0) x (e 1)) := by
  have i : ∀ k (v : Plane), Integrable fun x => fderiv ℝ η x v * a k x := fun k v =>
    integrable_test_mul (continuous_dir (hη.of_le (by exact_mod_cast le_top)) v)
      (hc.fderiv_apply ℝ v) (ha k).continuous
  have j : ∀ k (v : Plane), Integrable fun x => η x * fderiv ℝ (a k) x v := fun k v =>
    integrable_test_mul hη.continuous hc (continuous_dir (ha k) v)
  rw [integral_sub (i 1 _) (i 0 _), integral_fderiv_mul_of_contDiff (ha 1) hη hc,
    integral_fderiv_mul_of_contDiff (ha 0) hη hc]
  simp only [mul_sub]
  rw [integral_sub (j 1 _) (j 0 _)]
  ring

/-- The classical divergence of a `C¹` field satisfies the weak identity. -/
theorem integral_div_of_contDiff {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ 1 (a k))
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∫ x, (fderiv ℝ η x (e 0) * a 0 x + fderiv ℝ η x (e 1) * a 1 x) =
      -∫ x, η x * (fderiv ℝ (a 0) x (e 0) + fderiv ℝ (a 1) x (e 1)) := by
  have i : ∀ k (v : Plane), Integrable fun x => fderiv ℝ η x v * a k x := fun k v =>
    integrable_test_mul (continuous_dir (hη.of_le (by exact_mod_cast le_top)) v)
      (hc.fderiv_apply ℝ v) (ha k).continuous
  have j : ∀ k (v : Plane), Integrable fun x => η x * fderiv ℝ (a k) x v := fun k v =>
    integrable_test_mul hη.continuous hc (continuous_dir (ha k) v)
  rw [integral_add (i 0 _) (i 1 _), integral_fderiv_mul_of_contDiff (ha 0) hη hc,
    integral_fderiv_mul_of_contDiff (ha 1) hη hc]
  simp only [mul_add]
  rw [integral_add (j 0 _) (j 1 _)]
  ring

/-- A weak curl of a `C¹` field which is continuous is the classical curl, at every point. -/
theorem curl_eq_of_hasWeakCurl {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ 1 (a k))
    {F : Plane → ℝ} (hF : Continuous F) (h : HasWeakCurl a F) (x : Plane) :
    fderiv ℝ (a 1) x (e 0) - fderiv ℝ (a 0) x (e 1) = F x := by
  set G := fun x => fderiv ℝ (a 1) x (e 0) - fderiv ℝ (a 0) x (e 1) with hG
  have hGc : Continuous G := (continuous_dir (ha 1) _).sub (continuous_dir (ha 0) _)
  refine sub_eq_zero.1 (eq_zero_of_integral_mul_test (g := fun x => G x - F x) (hGc.sub hF)
    (fun η hη hc => ?_) x)
  have h1 := h.2 η hη hc
  rw [integral_curl_of_contDiff ha hη hc, neg_inj] at h1
  simp only [mul_sub]
  rw [integral_sub (integrable_test_mul hη.continuous hc hGc)
    (integrable_test_mul hη.continuous hc hF), sub_eq_zero]
  exact h1

/-- A weakly divergence free `C¹` field is divergence free at every point. -/
theorem div_eq_zero_of_hasWeakDiv {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ 1 (a k))
    (h : HasWeakDiv a 0) (x : Plane) :
    fderiv ℝ (a 0) x (e 0) + fderiv ℝ (a 1) x (e 1) = 0 := by
  refine eq_zero_of_integral_mul_test
    (g := fun x => fderiv ℝ (a 0) x (e 0) + fderiv ℝ (a 1) x (e 1))
    ((continuous_dir (ha 0) _).add (continuous_dir (ha 1) _)) (fun η hη hc => ?_) x
  have h1 := h.2 η hη hc
  rw [integral_div_of_contDiff ha hη hc, neg_inj] at h1
  simpa using h1

end Magnetic
