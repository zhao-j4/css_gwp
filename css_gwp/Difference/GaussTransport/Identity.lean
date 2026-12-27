module

public import css_gwp.Difference.WeakEnergy.Continuity
public import css_gwp.Introduction.Topology
import css_gwp.Caloric.Energy
public import css_gwp.Magnetic.Analysis.WeakDeriv.Product
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import css_gwp.Magnetic.Covariant.Iterated

/-!
# The curl of the heat source

For a finite-energy configuration `∂_jF₁₂ = -(Re(φ̄𝐃_jφ) + ∂_jG)`, and consequently
`heatPair 1 (∂_1ψ) - heatPair 0 (∂_2ψ) = ∫ ∂_jψ Im(φ̄𝐃^jφ)`: the curl of the right side of the
heat equation for `A` cancels the divergence of the current.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- A function which is in `L^p` on every ball, `p ≥ 1`, is locally integrable. -/
theorem locallyIntegrable_of_memLp_ball {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {h : Plane → E}
    (hh : ∀ R : ℝ, MemLp h p (volume.restrict (ball 0 R))) : LocallyIntegrable h volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Plane)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Plane) R)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  exact IntegrableOn.mono_set ((hh R).integrable hp) hR

/-- `φ̄ 𝐃_jφ` is locally integrable. -/
theorem FEConfig.locallyIntegrable_conj_φ_mul_Dφ (Z : FEConfig) (j : Fin 2) :
    LocallyIntegrable (fun x => conj (Z.φ x) * Z.Dφ j x) volume := by
  refine locallyIntegrable_of_memLp_ball le_rfl fun R => ?_
  have hφ : MemLp Z.φ 4 (volume.restrict (ball (0 : Plane) R)) :=
    Z.memLp_φ_four measure_ball_lt_top.ne Z.aestronglyMeasurable_φ
  have : IsFiniteMeasure (volume.restrict (ball (0 : Plane) R)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  have h2 : MemLp (fun x => conj (Z.φ x)) 2 (volume.restrict (ball (0 : Plane) R)) :=
    (hφ.mono_exponent (by norm_num)).star
  exact memLp_one_iff_integrable.2 (h2.integrable_mul ((Z.memLp_Dφ j).restrict _))

/-- The weak derivatives of the magnetic field: `∂_jF₁₂ = -(Re(φ̄𝐃_jφ) + ∂_jG)`. -/
theorem FEConfig.hasWeakDeriv_F (Z : FEConfig) (j : Fin 2) :
    HasWeakDeriv univ (e j) Z.F (fun x => -((conj (Z.φ x) * Z.Dφ j x).re + Z.dG j x)) := by
  have hφ4 : ∀ R : ℝ, MemLp Z.φ 4 (volume.restrict (ball (0 : Plane) R)) := fun R =>
    Z.memLp_φ_four measure_ball_lt_top.ne Z.aestronglyMeasurable_φ
  have hfin : ∀ R : ℝ, IsFiniteMeasure (volume.restrict (ball (0 : Plane) R)) := fun R =>
    ⟨by simpa using measure_ball_lt_top⟩
  have hφ2 : ∀ R : ℝ, MemLp Z.φ 2 (volume.restrict (ball (0 : Plane) R)) := fun R => by
    have := hfin R
    exact (hφ4 R).mono_exponent (by norm_num)
  have hd2 : ∀ R : ℝ, MemLp (fun x => Z.Dφ j x + Complex.I * ((Z.a j x : ℂ) * Z.φ x)) 2
      (volume.restrict (ball (0 : Plane) R)) := fun R => Z.memLp_dφ measure_ball_lt_top.ne j
  have hprod : ∀ f g : Plane → ℂ,
      (∀ R : ℝ, MemLp f 2 (volume.restrict (ball (0 : Plane) R))) →
      (∀ R : ℝ, MemLp g 2 (volume.restrict (ball (0 : Plane) R))) →
      LocallyIntegrableOn (fun x => ‖f x‖ * ‖g x‖) univ volume := fun f g hf hg => by
    rw [locallyIntegrableOn_univ]
    exact locallyIntegrable_of_memLp_ball le_rfl fun R =>
      memLp_one_iff_integrable.2 ((hf R).norm.integrable_mul (hg R).norm)
  have hw := Z.hasWeakDeriv_φ j
  have h1 := HasWeakDeriv.bilin (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) isOpen_univ hw hw
    (hprod _ _ hφ2 hφ2) (hprod _ _ hd2 hφ2) (hprod _ _ hφ2 hd2)
  have hc : HasWeakDeriv univ (e j) (fun _ : Plane => (1 / 2 : ℝ)) (fun _ => 0) := by
    have := hasWeakDeriv_of_contDiffOn (E := Plane) (Ω := univ) isOpen_univ
      (f := fun _ => (1 / 2 : ℝ)) contDiffOn_const (e j)
    simpa using this
  have h2 := (hc.sub (h1.const_smul (1 / 2 : ℝ))).sub (Z.weak_dG j)
  have e1 : (fun x => 1 / 2 - (1 / 2 : ℝ) • (innerSL ℝ (Z.φ x)) (Z.φ x) -
      gaussTension Z.φ (fun x => Z.da 0 1 x - Z.da 1 0 x) x) = Z.F := by
    funext x
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul, gaussTension,
      FEConfig.F]
    ring
  have e2 : (fun x => 0 - (1 / 2 : ℝ) •
        ((innerSL ℝ (Z.Dφ j x + Complex.I * ((Z.a j x : ℂ) * Z.φ x))) (Z.φ x) +
          (innerSL ℝ (Z.φ x)) (Z.Dφ j x + Complex.I * ((Z.a j x : ℂ) * Z.φ x))) - Z.dG j x) =
      fun x => -((conj (Z.φ x) * Z.Dφ j x).re + Z.dG j x) := by
    funext x
    have h3 : inner ℝ (Z.φ x) (Z.Dφ j x + Complex.I * ((Z.a j x : ℂ) * Z.φ x)) =
        (conj (Z.φ x) * Z.Dφ j x).re := by
      simp only [Complex.inner, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [innerSL_apply_apply, innerSL_apply_apply,
      real_inner_comm (Z.φ x) (Z.Dφ j x + Complex.I * ((Z.a j x : ℂ) * Z.φ x)), h3, smul_eq_mul]
    ring
  rw [e1, e2] at h2
  exact h2

/-- Second derivatives of smooth functions commute. -/
private theorem fderiv_fderiv_comm {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (v w x : Plane) :
    fderiv ℝ (fun y => fderiv ℝ χ y v) x w = fderiv ℝ (fun y => fderiv ℝ χ y w) x v :=
  fderiv_apply_comm (hχ.contDiffAt.of_le (by norm_cast)) w v

/-- The curl of the right side of the heat equation for `A`, tested against `ψ`, is the divergence
of the current: `heatPair 1 (∂_1ψ) - heatPair 0 (∂_2ψ) = ∫ ∂_jψ Im(φ̄𝐃^jφ)`. -/
theorem FEConfig.heatPair_curl (Z : FEConfig) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    Z.heatPair 1 (fun x => fderiv ℝ ψ x (e 0)) - Z.heatPair 0 (fun x => fderiv ℝ ψ x (e 1)) =
      ∫ x, (fderiv ℝ ψ x (e 0) * Z.current 0 x + fderiv ℝ ψ x (e 1) * Z.current 1 x) := by
  set d : Fin 2 → Plane → ℝ := fun k x => fderiv ℝ ψ x (e k) with hd
  have hds : ∀ k, ContDiff ℝ ∞ (d k) := fun k =>
    (hψ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hdc : ∀ k, HasCompactSupport (d k) := fun k => hψc.fderiv_apply ℝ (e k)
  set dd : Fin 2 → Fin 2 → Plane → ℝ := fun l k x => fderiv ℝ (d k) x (e l) with hdd
  have hddc : ∀ l k, Continuous (dd l k) := fun l k =>
    ((hds k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdds : ∀ l k, HasCompactSupport (dd l k) := fun l k => (hdc k).fderiv_apply ℝ (e l)
  -- integrability
  have hi : ∀ {χ h : Plane → ℝ}, Continuous χ → HasCompactSupport χ → LocallyIntegrable h volume →
      Integrable (fun x => χ x * h x) volume := fun hχ hχc hh =>
    hh.integrable_smul_left_of_hasCompactSupport hχ hχc
  have lda : ∀ j k, LocallyIntegrable (Z.da j k) volume := fun j k =>
    (Z.memLp_da j k).locallyIntegrable one_le_two
  have lF : LocallyIntegrable Z.F volume :=
    Z.memLp_F.locallyIntegrable one_le_two
  set R : Fin 2 → Plane → ℝ := fun j x => (conj (Z.φ x) * Z.Dφ j x).re with hR
  set P : Fin 2 → Plane → ℝ := fun j x => R j x + Z.dG j x with hP
  have lR : ∀ j, LocallyIntegrable (R j) volume := fun j => by
    have := Z.locallyIntegrable_conj_φ_mul_Dφ j
    exact locallyIntegrable_iff.2 fun K hK => (this.integrableOn_isCompact hK).re
  have lJ : ∀ j, LocallyIntegrable (Z.current j) volume := fun j => by
    have := Z.locallyIntegrable_conj_φ_mul_Dφ j
    exact locallyIntegrable_iff.2 fun K hK => (this.integrableOn_isCompact hK).im
  have lP : ∀ j, LocallyIntegrable (P j) volume := fun j =>
    (lR j).add ((Z.memLp_dG j).locallyIntegrable one_le_two)
  -- (A): the Laplacian terms
  have weak : ∀ m l : Fin 2, ∀ χ : Plane → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∀ k : Fin 2, (∫ x, fderiv ℝ χ x (e m) * Z.da l k x) =
        ∫ x, fderiv ℝ χ x (e l) * Z.da m k x := by
    intro m l χ hχ hχc k
    have hs : ∀ v : Plane, ContDiff ℝ ∞ fun x => fderiv ℝ χ x v := fun v =>
      (hχ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have h1 := (Z.weak_da l k).2.2 _ (hs (e m)) (hχc.fderiv_apply ℝ (e m)) (subset_univ _)
    have h2 := (Z.weak_da m k).2.2 _ (hs (e l)) (hχc.fderiv_apply ℝ (e l)) (subset_univ _)
    simp only [smul_eq_mul] at h1 h2
    have h3 : (∫ x, fderiv ℝ (fun y => fderiv ℝ χ y (e m)) x (e l) * Z.a k x) =
        ∫ x, fderiv ℝ (fun y => fderiv ℝ χ y (e l)) x (e m) * Z.a k x :=
      integral_congr_ae (Eventually.of_forall fun x => by
        change _ * _ = _ * _
        rw [fderiv_fderiv_comm hχ])
    linarith
  have hcomm : ∀ x, dd 0 1 x = dd 1 0 x := fun x => fderiv_fderiv_comm hψ (e 1) (e 0) x
  have hA1 : (∫ x, dd 1 0 x * Z.da 1 1 x) = ∫ x, dd 1 1 x * Z.da 0 1 x := by
    have := weak 0 1 (d 1) (hds 1) (hdc 1) 1
    change (∫ x, dd 0 1 x * Z.da 1 1 x) = ∫ x, dd 1 1 x * Z.da 0 1 x at this
    simpa only [hcomm] using this
  have hA0 : (∫ x, dd 0 1 x * Z.da 0 0 x) = ∫ x, dd 0 0 x * Z.da 1 0 x := by
    have := weak 1 0 (d 0) (hds 0) (hdc 0) 0
    change (∫ x, dd 1 0 x * Z.da 0 0 x) = ∫ x, dd 0 0 x * Z.da 1 0 x at this
    simpa only [hcomm] using this
  -- (B): the gradient terms
  have hPF : ∀ j k, (∫ x, d k x * P j x) = ∫ x, dd j k x * Z.F x := by
    intro j k
    have h1 := (Z.hasWeakDeriv_F j).2.2 (d k) (hds k) (hdc k) (subset_univ _)
    simp only [smul_eq_mul] at h1
    have h2 : (∫ x, d k x * -((conj (Z.φ x) * Z.Dφ j x).re + Z.dG j x)) =
        -∫ x, d k x * P j x := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hP, hR, mul_neg])
    rw [h2, neg_neg] at h1
    exact h1.symm
  -- the two pairings
  have idd : ∀ l k {h : Plane → ℝ}, LocallyIntegrable h volume →
      Integrable (fun x => dd l k x * h x) volume := fun l k _ hh => hi (hddc l k) (hdds l k) hh
  have id' : ∀ k {h : Plane → ℝ}, LocallyIntegrable h volume →
      Integrable (fun x => d k x * h x) volume := fun k _ hh => hi (hds k).continuous (hdc k) hh
  have h1 : Z.heatPair 1 (d 0) =
      -((∫ x, dd 0 0 x * Z.da 0 1 x) + ∫ x, dd 1 0 x * Z.da 1 1 x) +
        ((∫ x, d 0 x * P 1 x) + (∫ x, d 0 x * Z.current 0 x) + ∫ x, d 0 x * P 0 x) := by
    have e1 : Z.heatPair 1 (d 0) = ∫ x,
        (-(dd 0 0 x * Z.da 0 1 x + dd 1 0 x * Z.da 1 1 x) +
          (d 0 x * P 1 x + d 0 x * Z.current 0 x + d 0 x * P 0 x)) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [FEConfig.heatSource, Fin.sum_univ_two, eps, hdd, hP, hR, Fin.isValue,
        one_ne_zero, ite_false, ite_true, neg_mul, one_mul, zero_mul, add_zero]
      ring
    have hs := (idd 0 0 (lda 0 1)).fun_add (idd 1 0 (lda 1 1))
    have ht := ((id' 0 (lP 1)).fun_add (id' 0 (lJ 0))).fun_add (id' 0 (lP 0))
    rw [e1, integral_add hs.fun_neg ht, integral_neg, integral_add (idd 0 0 (lda 0 1))
      (idd 1 0 (lda 1 1)), integral_add ((id' 0 (lP 1)).fun_add (id' 0 (lJ 0))) (id' 0 (lP 0)),
      integral_add (id' 0 (lP 1)) (id' 0 (lJ 0))]
  have h0 : Z.heatPair 0 (d 1) =
      -((∫ x, dd 0 1 x * Z.da 0 0 x) + ∫ x, dd 1 1 x * Z.da 1 0 x) +
        ((∫ x, d 1 x * P 0 x) - (∫ x, d 1 x * Z.current 1 x) - ∫ x, d 1 x * P 1 x) := by
    have e0 : Z.heatPair 0 (d 1) = ∫ x,
        (-(dd 0 1 x * Z.da 0 0 x + dd 1 1 x * Z.da 1 0 x) +
          (d 1 x * P 0 x - d 1 x * Z.current 1 x - d 1 x * P 1 x)) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [FEConfig.heatSource, Fin.sum_univ_two, eps, hdd, hP, hR, Fin.isValue,
        zero_ne_one, ite_false, ite_true, one_mul, zero_mul, zero_add]
      ring
    have hs := (idd 0 1 (lda 0 0)).fun_add (idd 1 1 (lda 1 0))
    have hsub : Integrable (fun x => d 1 x * P 0 x - d 1 x * Z.current 1 x) volume :=
      Integrable.sub (id' 1 (lP 0)) (id' 1 (lJ 1))
    have ht : Integrable (fun x => d 1 x * P 0 x - d 1 x * Z.current 1 x - d 1 x * P 1 x)
        volume := Integrable.sub hsub (id' 1 (lP 1))
    rw [e0, integral_add hs.fun_neg ht, integral_neg, integral_add (idd 0 1 (lda 0 0))
      (idd 1 1 (lda 1 0)), integral_sub hsub (id' 1 (lP 1)),
      integral_sub (id' 1 (lP 0)) (id' 1 (lJ 1))]
  have hF : ∀ l k, (∫ x, dd l k x * Z.F x) =
      (∫ x, dd l k x * Z.da 0 1 x) - ∫ x, dd l k x * Z.da 1 0 x := fun l k => by
    rw [← integral_sub (idd l k (lda 0 1)) (idd l k (lda 1 0))]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [FEConfig.F, mul_sub])
  have hrhs : (∫ x, (d 0 x * Z.current 0 x + d 1 x * Z.current 1 x)) =
      (∫ x, d 0 x * Z.current 0 x) + ∫ x, d 1 x * Z.current 1 x :=
    integral_add (id' 0 (lJ 0)) (id' 1 (lJ 1))
  change Z.heatPair 1 (d 0) - Z.heatPair 0 (d 1) =
    ∫ x, (d 0 x * Z.current 0 x + d 1 x * Z.current 1 x)
  have hF10 : (∫ x, dd 0 1 x * Z.F x) = ∫ x, dd 1 0 x * Z.F x := by simp only [hcomm]
  rw [h1, h0, hrhs, hA1, hA0, hPF 0 0, hPF 0 1, hPF 1 0, hPF 1 1, hF10, hF 0 0, hF 1 1]
  ring

end Magnetic
