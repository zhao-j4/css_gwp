module

public import css_gwp.Conclusion.Distributional.Defs
import css_gwp.Caloric.CoulombGauge
import css_gwp.Conclusion.Limit.Fields
import css_gwp.Magnetic.Analysis.WeakDeriv.Product
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The two forms of Ampère's law

`-∂_jF₁₂ = Re(φ̄ 𝐃_jφ) + ∂_jG` in the sense of distributions, since `F₁₂ = ½(1 - |φ|²) - G`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

private theorem conn_e (b : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2) :
    conn b x (e j) = b j x := by
  simp [conn, e, Fin.sum_univ_two, PiLp.single_apply]
  fin_cases j <;> simp

/-- The scalar field is in `L⁴` on compact sets. -/
theorem FEConfig.memLp_four_restrict_φ (X : FEConfig) {K : Set Plane} (hK : IsCompact K) :
    MemLp X.φ 4 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have h1 : MemLp (fun x => ‖X.φ x‖ ^ 2) 2 (volume.restrict K) := by
    have h2 := (memLp_const (1 : ℝ) (p := 2) (μ := volume.restrict K)).sub
      (X.memLp_charge.restrict K)
    refine h2.ae_eq (Eventually.of_forall fun x => ?_)
    simp
  have h3 := (X.memLp_restrict_φ K hK).aestronglyMeasurable
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) h1.aestronglyMeasurable]
    at h1
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) h3]
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) h1
  rw [eNorm_pow, eNorm_norm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `∂_j|φ|² = 2 Re(φ̄ 𝐃_jφ)` in the sense of distributions. -/
theorem FEConfig.hasWeakDeriv_normSq (X : FEConfig) (j : Fin 2) :
    HasWeakDeriv univ (e j) (fun x => ‖X.φ x‖ ^ 2)
      (fun x => 2 * (conj (X.φ x) * X.Dφ j x).re) := by
  have hφ := (X.weak_Dφ j).2
  simp only [conn_e] at hφ
  have hloc : ∀ {f : Plane → ℝ}, (∀ K, IsCompact K → IntegrableOn f K) →
      LocallyIntegrableOn f univ := fun {f} hf =>
    (locallyIntegrableOn_univ).2 ((locallyIntegrable_iff).2 hf)
  have h2 : ∀ K, IsCompact K → MemLp X.φ 2 (volume.restrict K) := X.memLp_restrict_φ
  have hd : ∀ K, IsCompact K → MemLp (fun x => X.Dφ j x + Complex.I * (X.a j x : ℂ) * X.φ x) 2
      (volume.restrict K) := fun K hK => by
    have h4 : MemLp (fun x => ((X.a j x : ℝ) : ℂ)) 4 (volume.restrict K) :=
      ((X.memLp_a j).restrict K).ofReal
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      norm_num⟩
    have h5 : MemLp (fun x => ((X.a j x : ℝ) : ℂ) * X.φ x) 2 (volume.restrict K) :=
      h4.fun_mul (X.memLp_four_restrict_φ hK)
    refine ((X.memLp_Dφ j).restrict K).add ((h5.const_mul Complex.I).ae_eq
      (Eventually.of_forall fun x => ?_))
    simp only [mul_assoc]
  have hB : ∀ z w : ℂ, (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) z w = (conj z * w).re := fun z w => by
    rw [mul_comm]
    rfl
  have key := HasWeakDeriv.bilin (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) isOpen_univ hφ hφ
    (hloc fun K hK => (h2 K hK).norm.integrable_mul (h2 K hK).norm)
    (hloc fun K hK => (hd K hK).norm.integrable_mul (h2 K hK).norm)
    (hloc fun K hK => (h2 K hK).norm.integrable_mul (hd K hK).norm)
  refine key.congr_ae (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · simp only [hB]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · simp only [hB]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- The two forms of Ampère's law agree: `-∂_jF₁₂ = Re(φ̄ 𝐃_jφ) + ∂_jG` weakly. -/
theorem FEConfig.amperePair_eq (X : FEConfig) (j : Fin 2) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : X.amperePair j ψ = ∫ x, X.elecField j x * ψ x := by
  have hF : HasWeakDeriv univ (e j) X.F
      (fun x => -(conj (X.φ x) * X.Dφ j x).re - X.dG j x) := by
    have h1 := ((X.hasWeakDeriv_normSq j).const_smul (-(1 / 2) : ℝ)).sub (X.weak_dG j)
    have h2 := (hasWeakDeriv_of_contDiffOn isOpen_univ
      (contDiff_const (c := (1 / 2 : ℝ)) (E := Plane)).contDiffOn (e j)).add h1
    refine h2.congr_ae (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · simp only [gaussTension, FEConfig.F, smul_eq_mul]
      ring
    · simp only [fderiv_const_apply, smul_eq_mul]
      simp
  have h3 := hF.2.2 ψ hψ hc (subset_univ _)
  have hint : ∀ {f : Plane → ℝ}, LocallyIntegrable f → Integrable fun x => f x * ψ x :=
    fun {f} hf => (hf.integrable_smul_right_of_hasCompactSupport hψ.continuous hc)
  have hloc := locallyIntegrableOn_univ.1 hF.2.1
  have hlocF := locallyIntegrableOn_univ.1 hF.1
  have hcur : LocallyIntegrable fun x => -(∑ k, eps j k * X.current k x) := by
    refine (locallyIntegrable_finsetSum _ fun k _ => ?_).neg
    refine (locallyIntegrable_iff).2 fun K hK => ?_
    refine Integrable.const_mul ?_ _
    have h4 : Integrable (fun x => conj (X.φ x) * X.Dφ k x) (volume.restrict K) :=
      (X.memLp_restrict_φ K hK).star.integrable_mul ((X.memLp_Dφ k).restrict K)
    exact h4.im
  have hd : Integrable fun x => X.F x * fderiv ℝ ψ x (e j) :=
    hlocF.integrable_smul_right_of_hasCompactSupport
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (e j))
  have h5 : (∫ x, X.F x * fderiv ℝ ψ x (e j)) =
      ∫ x, ((conj (X.φ x) * X.Dφ j x).re + X.dG j x) * ψ x := by
    rw [← integral_neg] at h3
    simp only [smul_eq_mul] at h3
    rw [show (fun x => X.F x * fderiv ℝ ψ x (e j)) = fun x => fderiv ℝ ψ x (e j) * X.F x from
      funext fun x => mul_comm _ _, h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have h6 : Integrable fun x => ((conj (X.φ x) * X.Dφ j x).re + X.dG j x) * ψ x := by
    refine (hint hloc.neg).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply]
    ring
  rw [FEConfig.amperePair, integral_add (hint hcur) hd, h5, ← integral_add (hint hcur) h6]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [FEConfig.elecField]
  ring

end Magnetic
