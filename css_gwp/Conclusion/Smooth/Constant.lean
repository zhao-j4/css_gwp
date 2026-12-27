module

public import css_gwp.Caloric.ExtDefs
import css_gwp.Conclusion.Smooth.Coulomb
import css_gwp.Magnetic.Helmholtz
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# Section 11: gauge transformations between data in Coulomb gauge are constant

If two configurations in Coulomb gauge have smooth potentials which differ by `∇χ ∈ L⁴`, then `χ`
is constant.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A smooth gauge function with `∇χ ∈ L⁴` which maps a potential in Coulomb gauge to a potential in
Coulomb gauge is constant. -/
theorem eq_const_of_isCoulomb_gauge {X Y : FEConfig} (hX : X.IsCoulomb) (hY : Y.IsCoulomb)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h4 : ∀ k, MemLp (fun x => fderiv ℝ χ x (e k)) 4 volume) {a : Fin 2 → Plane → ℝ}
    (ha : ∀ k, ContDiff ℝ ∞ (a k)) (hXa : ∀ k, X.a k = a k)
    (hYa : ∀ k, Y.a k = fun x => a k x + fderiv ℝ χ x (e k)) (x y : Plane) : χ x = χ y := by
  set B : Fin 2 → Plane → ℝ := fun k x => fderiv ℝ χ x (e k) with hBdef
  have hB : ∀ k, ContDiff ℝ ∞ (B k) := fun k =>
    (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd : ∀ {f : Plane → ℝ}, ContDiff ℝ ∞ f → ∀ v, Continuous fun x => fderiv ℝ f x v :=
    fun hf v => (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  -- the divergence
  have hdiv : ∀ z, fderiv ℝ (B 0) z (e 0) + fderiv ℝ (B 1) z (e 1) = 0 := by
    have hae : (fun z => fderiv ℝ (B 0) z (e 0) + fderiv ℝ (B 1) z (e 1)) =ᵐ[volume]
        fun _ => 0 := by
      have h1 : ∀ k, X.da k k =ᵐ[volume] fun z => fderiv ℝ (a k) z (e k) := fun k =>
        X.da_ae_eq_fderiv (ha k) (hXa k)
      have h2 : ∀ k, Y.da k k =ᵐ[volume]
          fun z => fderiv ℝ (a k) z (e k) + fderiv ℝ (B k) z (e k) := fun k => by
        refine (Y.da_ae_eq_fderiv ((ha k).add (hB k)) (hYa k)).trans (.of_eq ?_)
        funext z
        rw [fderiv_fun_add ((ha k).differentiable (by simp) z) ((hB k).differentiable (by simp) z),
          add_apply]
      filter_upwards [hX, hY, h1 0, h1 1, h2 0, h2 1] with z hz hz' e0 e1 f0 f1
      rw [e0, e1] at hz
      rw [f0, f1] at hz'
      linarith
    exact congrFun ((((hd (hB 0) _).add (hd (hB 1) _)).ae_eq_iff_eq volume continuous_const).1 hae)
  have hsym : ∀ z, fderiv ℝ (B 1) z (e 0) = fderiv ℝ (B 0) z (e 1) := by
    intro z
    have h2 : ContDiffAt ℝ 2 χ z := (hχ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
    have hD : DifferentiableAt ℝ (fderiv ℝ χ) z :=
      (hχ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
    have hfd : ∀ v w : Plane, fderiv ℝ (fun x => fderiv ℝ χ x v) z w =
        fderiv ℝ (fderiv ℝ χ) z w v := fun v w => by
      rw [fderiv_clm_apply hD (differentiableAt_const v)]
      simp
    simp only [hBdef, hfd]
    exact (h2.isSymmSndFDerivAt (by simp)).eq _ _
  have hw : ∀ k v : Fin 2, ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ z, fderiv ℝ ψ z (e v) * B k z = -∫ z, ψ z * fderiv ℝ (B k) z (e v) := by
    intro k v ψ hψ hc
    have h := hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
      ((hB k).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn (e v)
    simpa only [smul_eq_mul] using h.2.2 ψ hψ hc (subset_univ _)
  have hi : ∀ k v : Fin 2, ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun z => fderiv ℝ ψ z (e v) * B k z) ∧
        Integrable (fun z => ψ z * fderiv ℝ (B k) z (e v)) := by
    intro k v ψ hψ hc
    exact ⟨((hd hψ _).mul (hB k).continuous).integrable_of_hasCompactSupport
        ((hc.fderiv_apply ℝ (e v)).mul_right),
      (hψ.continuous.mul (hd (hB k) _)).integrable_of_hasCompactSupport hc.mul_right⟩
  have hzero : ∀ j : Fin 2, B j =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_div_curl_free (p := 4) (by norm_num) (by norm_num) h4
      (fun ψ hψ hc => ?_) (fun ψ hψ hc => ?_)
    · rw [integral_add (hi 0 0 ψ hψ hc).1 (hi 1 1 ψ hψ hc).1, hw 0 0 ψ hψ hc, hw 1 1 ψ hψ hc,
        ← neg_add, ← integral_add (hi 0 0 ψ hψ hc).2 (hi 1 1 ψ hψ hc).2, neg_eq_zero]
      refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
      simp only [Pi.zero_apply, ← mul_add, hdiv, mul_zero]
    · rw [integral_sub (hi 1 0 ψ hψ hc).1 (hi 0 1 ψ hψ hc).1, hw 1 0 ψ hψ hc, hw 0 1 ψ hψ hc]
      simp only [hsym, sub_self]
  have h0 : ∀ j z, B j z = 0 := fun j =>
    congrFun (((hB j).continuous.ae_eq_iff_eq volume continuous_const).1 (hzero j))
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hχ.differentiable (by simp)) (fun z => ?_) x y
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v 0 • e 0 + v 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e]
  rw [hv, map_add, map_smul, map_smul]
  change v 0 • B 0 z + v 1 • B 1 z = 0
  rw [h0, h0, smul_zero, smul_zero, add_zero]

end Magnetic
