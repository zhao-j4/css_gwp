module

public import css_gwp.Difference.GaussTransport.Identity
public import css_gwp.Difference.WeakEnergy
import css_gwp.Caloric.Energy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The Gauss tension field of a finite-energy solution is transported

For a solution of (CSS-DT) in the energy class, `∂_t ∫ G ψ = 0` for every test function `ψ`:
the derivative of `∫ |φ|² ψ` is given by the energy identity `hasDerivAt_weak_sq`, the one of
`∫ F₁₂ ψ` by the heat equation for `A`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Functions in `L⁴` and `L²` have a product in `L^{4/3}`. -/
private theorem memLp_mul_four_two {μ : Measure Plane} {f g : Plane → ℂ} (hf : MemLp f 4 μ)
    (hg : MemLp g 2 μ) : MemLp (fun x => f x * g x) (4 / 3) μ := by
  have : ENNReal.HolderTriple 4 2 (4 / 3) := ⟨by
    rw [ENNReal.inv_div (Or.inr (by norm_num)) (Or.inr (by norm_num)),
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      show (3 : ℝ≥0∞) = 1 + 2 by norm_num, mul_add, mul_one, mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]⟩
  exact MemLp.mul (p := 4) (q := 2) (r := 4 / 3) hf hg

/-- The derivative in time of `∫ ψ |φ|²` is `2 ∫ ∂_jψ Im(φ̄𝐃^jφ)`: the charge is conserved
locally. -/
private theorem hasDerivAt_charge {lam T : ℝ} {X : ℝ → FEConfig}
    (h : IsSolutionDT lam (Icc 0 T) X) {t : ℝ} (ht : t ∈ Ioo 0 T) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    HasDerivAt (fun r => ∫ x, ψ x * ‖(X r).φ x‖ ^ 2)
      (2 * ∫ x, (fderiv ℝ ψ x (e 0) * (X t).current 0 x +
        fderiv ℝ ψ x (e 1) * (X t).current 1 x)) t := by
  have h43 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  set u : ℝ → Plane → ℂ := fun r => (X r).φ with hu
  set du : ℝ → Fin 2 → Plane → ℂ := fun r j x =>
    (X r).Dφ j x + Complex.I * (((X r).a j x : ℂ) * (X r).φ x) with hdu
  set f : ℝ → Fin 2 → Plane → ℂ := fun r j x => Complex.I * (X r).Dφ j x with hf
  set c : ℝ → Plane → ℂ := fun r x =>
    (((X r).da 0 0 x + (X r).da 1 1 x + lam / 2 * (1 - ‖(X r).φ x‖ ^ 2) : ℝ) : ℂ) with hc
  set g : ℝ → Plane → ℂ := fun r x => (((X r).a 0 x : ℂ) * (X r).Dφ 0 x +
    ((X r).a 1 x : ℂ) * (X r).Dφ 1 x) + Complex.I * (c r x * (X r).φ x) with hg
  have hB : ∀ R : ℝ, volume (ball (0 : Plane) R) ≠ ⊤ := fun R => measure_ball_lt_top.ne
  have hfin : ∀ R : ℝ, IsFiniteMeasure (volume.restrict (ball (0 : Plane) R)) := fun R =>
    ⟨by simpa using measure_ball_lt_top⟩
  have hmφ : ∀ (Z : FEConfig) (R : ℝ), MemLp Z.φ 4 (volume.restrict (ball (0 : Plane) R)) :=
    fun Z R => Z.memLp_φ_four (hB R) Z.aestronglyMeasurable_φ
  have hma : ∀ (Z : FEConfig) (R : ℝ) (j : Fin 2),
      MemLp (fun x => (Z.a j x : ℂ)) 4 (volume.restrict (ball (0 : Plane) R)) := fun Z R j =>
    ((Z.memLp_a j).ofReal (K := ℂ)).restrict _
  have hmD : ∀ (Z : FEConfig) (R : ℝ) (j : Fin 2),
      MemLp (Z.Dφ j) 2 (volume.restrict (ball (0 : Plane) R)) := fun Z R j =>
    (Z.memLp_Dφ j).restrict _
  have hmc : ∀ r (R : ℝ), MemLp (c r) 2 (volume.restrict (ball (0 : Plane) R)) := fun r R =>
    (((((X r).memLp_da 0 0).add ((X r).memLp_da 1 1)).add
      ((X r).memLp_charge.const_mul (lam / 2))).ofReal (K := ℂ)).restrict _
  have hmg : ∀ r (R : ℝ), MemLp (g r) (4 / 3) (volume.restrict (ball (0 : Plane) R)) := by
    intro r R
    have h1 := fun j => memLp_mul_four_two (hma (X r) R j) (hmD (X r) R j)
    have h2 : MemLp (fun x => c r x * (X r).φ x) (4 / 3)
        (volume.restrict (ball (0 : Plane) R)) := by
      simpa only [mul_comm] using memLp_mul_four_two (hmφ (X r) R) (hmc r R)
    exact ((h1 0).add (h1 1)).add (h2.const_mul Complex.I)
  -- continuity in time
  have hX : Tendsto X (𝓝 t) (𝓝 (X t)) :=
    (h.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)).tendsto
  have cφ := fun R => FEConfig.tendsto_eLpNorm_φ hX (hB R)
  have cdu := fun R j => FEConfig.tendsto_eLpNorm_dφ hX (hB R) j
  have cD : ∀ (R : ℝ) j, Tendsto (fun r => eLpNorm (fun x => (X r).Dφ j x - (X t).Dφ j x) 2
      (volume.restrict (ball (0 : Plane) R))) (𝓝 t) (𝓝 0) := fun R j =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (FEConfig.tendsto_eLpNorm_Dφ hX j) (fun _ => zero_le)
      fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self
  have cf : ∀ (R : ℝ) j, Tendsto (fun r => eLpNorm (fun x => f r j x - f t j x) 2
      (volume.restrict (ball (0 : Plane) R))) (𝓝 t) (𝓝 0) := by
    intro R j
    refine (cD R j).congr fun r => ?_
    have e : (fun x => f r j x - f t j x) =
        Complex.I • fun x => (X r).Dφ j x - (X t).Dφ j x := by
      funext x
      simp only [hf, Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [e, eLpNorm_const_smul, show ‖Complex.I‖ₑ = 1 by
      rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one], one_mul]
  have ca : ∀ (R : ℝ) j, Tendsto (fun r => eLpNorm (fun x => ((X r).a j x : ℂ) -
      ((X t).a j x : ℂ)) 4 (volume.restrict (ball (0 : Plane) R))) (𝓝 t) (𝓝 0) := by
    intro R j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (FEConfig.tendsto_eLpNorm_a hX j) (fun _ => zero_le) fun r => ?_
    have hm : AEStronglyMeasurable (fun x => (X r).a j x - (X t).a j x) volume :=
      (((X r).memLp_a j).sub ((X t).memLp_a j)).aestronglyMeasurable
    have e : (fun x => ((X r).a j x : ℂ) - ((X t).a j x : ℂ)) =
        fun x => (((X r).a j x - (X t).a j x : ℝ) : ℂ) := by
      funext x
      rw [Complex.ofReal_sub]
    rw [e]
    exact (eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hm.restrict) hm.restrict (Eventually.of_forall fun x => Complex.norm_real _)).le.trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have cc : ∀ R : ℝ, Tendsto (fun r => eLpNorm (fun x => c r x - c t x) 2
      (volume.restrict (ball (0 : Plane) R))) (𝓝 t) (𝓝 0) := by
    intro R
    have hq : Tendsto (fun r => eLpNorm (fun x => ‖(X r).φ x‖ ^ 2 - ‖(X t).φ x‖ ^ 2) 2 volume)
        (𝓝 t) (𝓝 0) := FEConfig.tendsto_eLpNorm_normSq hX
    have h1 := ((FEConfig.tendsto_eLpNorm_da hX 0 0).add (FEConfig.tendsto_eLpNorm_da hX 1 1)).add
      (ENNReal.Tendsto.const_mul (a := ‖lam / 2‖ₑ) hq (Or.inr (by simp)))
    rw [add_zero, mul_zero, add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun r => ?_
    set d : Plane → ℝ := ((fun x => (X r).da 0 0 x - (X t).da 0 0 x) +
      fun x => (X r).da 1 1 x - (X t).da 1 1 x) -
        (lam / 2) • fun x => ‖(X r).φ x‖ ^ 2 - ‖(X t).φ x‖ ^ 2 with hd
    have m1 : ∀ j, AEStronglyMeasurable (fun x => (X r).da j j x - (X t).da j j x) volume :=
      fun j => (((X r).memLp_da j j).sub ((X t).memLp_da j j)).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun x => ‖(X r).φ x‖ ^ 2 - ‖(X t).φ x‖ ^ 2) volume :=
      ((X r).aestronglyMeasurable_φ.norm.pow 2).sub ((X t).aestronglyMeasurable_φ.norm.pow 2)
    have md : AEStronglyMeasurable d volume := ((m1 0).add (m1 1)).sub (m2.const_smul (lam / 2))
    have e : (fun x => c r x - c t x) = fun x => ((d x : ℝ) : ℂ) := by
      funext x
      simp only [hc, hd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e]
    refine (eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
      md.restrict) md.restrict (Eventually.of_forall fun x => Complex.norm_real _)).le.trans
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_)
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) ?_)
    rw [eLpNorm_const_smul]
  have cg : ∀ R : ℝ, Tendsto (fun r => eLpNorm (fun x => g r x - g t x) (4 / 3)
      (volume.restrict (ball (0 : Plane) R))) (𝓝 t) (𝓝 0) := by
    intro R
    have : ENNReal.HolderTriple 4 2 (4 / 3) := ⟨by
      rw [ENNReal.inv_div (Or.inr (by norm_num)) (Or.inr (by norm_num)),
        show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
        show (3 : ℝ≥0∞) = 1 + 2 by norm_num, mul_add, mul_one, mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]⟩
    have c1 : ∀ j, Tendsto (fun r => eLpNorm (fun x => ((X r).a j x : ℂ) * (X r).Dφ j x -
        ((X t).a j x : ℂ) * (X t).Dφ j x) (4 / 3) (volume.restrict (ball (0 : Plane) R)))
        (𝓝 t) (𝓝 0) := fun j =>
      tendsto_eLpNorm_mul_sub (p := 4) (q := 2) h43 one_le_two (hma (X t) R j) (hmD (X t) R j)
        (Eventually.of_forall fun r => (hma (X r) R j).aestronglyMeasurable)
        (Eventually.of_forall fun r => (hmD (X r) R j).aestronglyMeasurable) (ca R j) (cD R j)
    have c2 : Tendsto (fun r => eLpNorm (fun x => (X r).φ x * c r x - (X t).φ x * c t x) (4 / 3)
        (volume.restrict (ball (0 : Plane) R))) (𝓝 t) (𝓝 0) :=
      tendsto_eLpNorm_mul_sub (p := 4) (q := 2) h43 one_le_two (hmφ (X t) R) (hmc t R)
        (Eventually.of_forall fun r => (hmφ (X r) R).aestronglyMeasurable)
        (Eventually.of_forall fun r => (hmc r R).aestronglyMeasurable) (cφ R) (cc R)
    have h1 := ((c1 0).add (c1 1)).add c2
    rw [add_zero, add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun r => ?_
    have m1 : ∀ j, AEStronglyMeasurable (fun x => ((X r).a j x : ℂ) * (X r).Dφ j x -
        ((X t).a j x : ℂ) * (X t).Dφ j x) (volume.restrict (ball (0 : Plane) R)) := fun j =>
      ((hma (X r) R j).aestronglyMeasurable.mul (hmD (X r) R j).aestronglyMeasurable).sub
        ((hma (X t) R j).aestronglyMeasurable.mul (hmD (X t) R j).aestronglyMeasurable)
    have e : (fun x => g r x - g t x) =
        ((fun x => ((X r).a 0 x : ℂ) * (X r).Dφ 0 x - ((X t).a 0 x : ℂ) * (X t).Dφ 0 x) +
          fun x => ((X r).a 1 x : ℂ) * (X r).Dφ 1 x - ((X t).a 1 x : ℂ) * (X t).Dφ 1 x) +
        Complex.I • fun x => (X r).φ x * c r x - (X t).φ x * c t x := by
      funext x
      simp only [hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (eLpNorm_add_le h43).trans (add_le_add (eLpNorm_add_le h43) ?_)
    rw [eLpNorm_const_smul, show ‖Complex.I‖ₑ = 1 by
      rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one], one_mul]
  -- the energy identity
  have key := hasDerivAt_weak_sq (a := 0) (b := T) (t := t) ht (u := u) (du := du) (f := f)
    (g := g) (η := ψ) hψ hψc (fun r _ j => (X r).hasWeakDeriv_φ j)
    (fun r _ R => ⟨hmφ (X r) R, fun j => ⟨(X r).memLp_dφ (hB R) j,
      (hmD (X r) R j).const_mul Complex.I⟩, hmg r R⟩)
    (fun R => by
      have h1 := ((cφ R).add (tendsto_finsetSum (Finset.univ : Finset (Fin 2))
        fun j _ => (cdu R j).add (cf R j))).add (cg R)
      simp only [add_zero, Finset.sum_const_zero] at h1
      exact h1)
    (fun χ hχ hχc r hr => by
      have h1 := h.schrodinger χ hχ hχc r (by rwa [interior_Icc])
      refine h1.congr_deriv ?_
      rw [FEConfig.schrPair, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hf, hg, hc, Fin.sum_univ_two]
      linear_combination (-(χ x : ℂ) * (((X r).a 0 x : ℂ) * (X r).Dφ 0 x +
        ((X r).a 1 x : ℂ) * (X r).Dφ 1 x)) * Complex.I_mul_I)
  refine key.congr_deriv (congrArg (2 * ·) ?_)
  -- the value of the derivative
  have hpt : ∀ x, (-(∑ j, (((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * conj (u t x) +
        (ψ x : ℂ) * conj (du t j x)) * f t j x) + (ψ x : ℂ) * conj (u t x) * g t x).re =
      fderiv ℝ ψ x (e 0) * (X t).current 0 x + fderiv ℝ ψ x (e 1) * (X t).current 1 x := by
    intro x
    simp only [hu, hdu, hf, hg, hc, Fin.sum_univ_two, FEConfig.current, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im]
    ring
  set I : Plane → ℂ := fun x => -(∑ j, (((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * conj (u t x) +
    (ψ x : ℂ) * conj (du t j x)) * f t j x) + (ψ x : ℂ) * conj (u t x) * g t x with hI
  have hIint : Integrable I volume := by
    obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_ball (0 : Plane)
    set μ : Measure Plane := volume.restrict (ball (0 : Plane) R) with hμ
    have := hfin R
    have hsupp : Function.support I ⊆ ball (0 : Plane) R := by
      intro x hx
      by_contra hxR
      have h1 : x ∉ tsupport ψ := fun h => hxR (hR h)
      have h2 : fderiv ℝ ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => h1 (tsupport_fderiv_subset ℝ h)
      exact hx (by simp [hI, h2, image_eq_zero_of_notMem_tsupport h1])
    refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
    have : ENNReal.HolderTriple 4 (4 / 3) 1 := ⟨by
      rw [ENNReal.inv_div (Or.inr (by norm_num)) (Or.inr (by norm_num)), inv_one, ← one_div,
        ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]⟩
    have hψr : ∀ v : Plane, MemLp (fun x => ((fderiv ℝ ψ x v : ℝ) : ℂ)) ⊤ μ := fun v => by
      have hcont : Continuous fun x => fderiv ℝ ψ x v :=
        (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hψc.fderiv_apply ℝ v)
      exact memLp_top_of_bound (Complex.continuous_ofReal.comp hcont).aestronglyMeasurable C
        (Eventually.of_forall fun x => (Complex.norm_real _).le.trans (hC x))
    have hψm : MemLp (fun x => (ψ x : ℂ)) ⊤ μ := by
      obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
      exact memLp_top_of_bound
        (Complex.continuous_ofReal.comp hψ.continuous).aestronglyMeasurable C
        (Eventually.of_forall fun x => (Complex.norm_real _).le.trans (hC x))
    have hφ2 : MemLp (fun x => conj (u t x)) 2 μ :=
      ((hmφ (X t) R).mono_exponent (by norm_num)).star
    have hfm : ∀ j, MemLp (f t j) 2 μ := fun j => (hmD (X t) R j).const_mul Complex.I
    have hterm : ∀ j, Integrable (fun x => (((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * conj (u t x) +
        (ψ x : ℂ) * conj (du t j x)) * f t j x) μ := by
      intro j
      have h1 : MemLp (fun x => ((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * conj (u t x)) 2 μ :=
        MemLp.mul (p := ⊤) (q := 2) (r := 2) (hψr (e j)) hφ2
      have h2 : MemLp (fun x => (ψ x : ℂ) * conj (du t j x)) 2 μ :=
        MemLp.mul (p := ⊤) (q := 2) (r := 2) hψm ((X t).memLp_dφ (hB R) j).star
      exact (h1.add h2).integrable_mul (hfm j)
    have hlast : Integrable (fun x => (ψ x : ℂ) * conj (u t x) * g t x) μ := by
      have h1 : MemLp (fun x => (ψ x : ℂ) * conj (u t x)) 4 μ :=
        MemLp.mul (p := ⊤) (q := 4) (r := 4) hψm (hmφ (X t) R).star
      exact h1.integrable_mul (q := 4 / 3) (hmg t R)
    exact (integrable_finsetSum _ fun j _ => hterm j).neg.add hlast
  change (∫ x, I x).re = _
  have h1 : (∫ x, (I x).re) = (∫ x, I x).re := integral_re hIint
  rw [← h1]
  exact integral_congr_ae (Eventually.of_forall hpt)

/-- The **Gauss tension field** of a finite-energy solution of (CSS-DT) is transported:
`G(t) = G(0)` a.e. (Section 10). -/
theorem IsSolutionDT.gauss_eq {lam T : ℝ} {X : ℝ → FEConfig} (h : IsSolutionDT lam (Icc 0 T) X)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (X t).G =ᵐ[volume] (X 0).G := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]
  have hGl : ∀ r, LocallyIntegrable (X r).G volume := fun r =>
    (X r).memLp_G_two.locallyIntegrable one_le_two
  have key : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, ψ x * (X t).G x) = ∫ x, ψ x * (X 0).G x := by
    intro ψ hψ hψc
    have hψ2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψc
    set Φ : ℝ → ℝ := fun r => ∫ x, ψ x * (X r).G x with hΦ
    -- continuity on `[0, T]`
    have hcont : ContinuousOn Φ (Icc 0 T) := by
      intro r hr
      have h1 := FEConfig.tendsto_eLpNorm_G (h.continuousOn r hr)
      have hint : ∀ s, Integrable (fun x => ψ x * (X s).G x) volume := fun s =>
        hψ2.integrable_mul (X s).memLp_G_two
      refine tendsto_integral_of_L1' (fun x => ψ x * (X r).G x)
        (Eventually.of_forall hint) ?_
      have h2 := ENNReal.Tendsto.const_mul (a := eLpNorm ψ 2 volume) h1
        (Or.inr hψ2.eLpNorm_lt_top.ne)
      rw [mul_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun s => ?_
      have hm : AEStronglyMeasurable (fun x => (X s).G x - (X r).G x) volume :=
        ((X s).memLp_G_two.sub (X r).memLp_G_two).aestronglyMeasurable
      have e : ((fun x => ψ x * (X s).G x) - fun x => ψ x * (X r).G x) =
          ψ • fun x => (X s).G x - (X r).G x := by
        funext x
        simp only [Pi.sub_apply, Pi.smul_apply', smul_eq_mul, mul_sub]
      rw [e]
      exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hψ2.aestronglyMeasurable hm
    -- the derivative vanishes on `(0, T)`
    have hder : ∀ r ∈ Ioo 0 T, HasDerivAt Φ 0 r := by
      intro r hr
      set d : Fin 2 → Plane → ℝ := fun k x => fderiv ℝ ψ x (e k) with hd
      have hds : ∀ k, ContDiff ℝ ∞ (d k) := fun k =>
        (hψ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
      have hdc : ∀ k, HasCompactSupport (d k) := fun k => hψc.fderiv_apply ℝ (e k)
      have hψint : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hψc
      have hval : ∀ s, Φ s = (1 / 2) * (∫ x, ψ x) - (1 / 2) * (∫ x, ψ x * ‖(X s).φ x‖ ^ 2) -
          ((∫ x, d 1 x * (X s).a 0 x) - ∫ x, d 0 x * (X s).a 1 x) := by
        intro s
        have ic : Integrable (fun x => ψ x * (1 - ‖(X s).φ x‖ ^ 2)) volume :=
          hψ2.integrable_mul (X s).memLp_charge
        have iq : Integrable (fun x => ψ x * ‖(X s).φ x‖ ^ 2) volume :=
          (hψint.sub ic).congr (Eventually.of_forall fun x => by
            simp only [Pi.sub_apply]; ring)
        have ida : ∀ j k, Integrable (fun x => ψ x * (X s).da j k x) volume := fun j k =>
          hψ2.integrable_mul ((X s).memLp_da j k)
        have hw : ∀ j k : Fin 2, (∫ x, d j x * (X s).a k x) = -∫ x, ψ x * (X s).da j k x := by
          intro j k
          have := ((X s).weak_da j k).2.2 ψ hψ hψc (subset_univ _)
          simpa only [smul_eq_mul, hd] using this
        have e1 : Φ s = ∫ x, ((1 / 2) * ψ x - (1 / 2) * (ψ x * ‖(X s).φ x‖ ^ 2) -
            (ψ x * (X s).da 0 1 x - ψ x * (X s).da 1 0 x)) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [FEConfig.G, FEConfig.F, gaussTension]
          ring
        have j1 : Integrable (fun x => (1 / 2) * ψ x - (1 / 2) * (ψ x * ‖(X s).φ x‖ ^ 2))
            volume := Integrable.sub (hψint.const_mul _) (iq.const_mul _)
        have j2 : Integrable (fun x => ψ x * (X s).da 0 1 x - ψ x * (X s).da 1 0 x) volume :=
          Integrable.sub (ida 0 1) (ida 1 0)
        rw [e1, integral_sub j1 j2, integral_sub (hψint.const_mul _) (iq.const_mul _),
          integral_sub (ida 0 1) (ida 1 0), integral_const_mul, integral_const_mul, hw 1 0,
          hw 0 1]
        ring
      have hri : r ∈ interior (Icc (0 : ℝ) T) := by rwa [interior_Icc]
      have hA : ∀ j k : Fin 2, HasDerivAt (fun s => ∫ x, d k x * (X s).a j x)
          ((X r).heatPair j (d k)) r := by
        intro j k
        have h1 := h.heat j (d k) (hds k) (hdc k) r hri
        simpa only [mul_comm] using h1
      have hM := hasDerivAt_charge h hr hψ hψc
      have h1 := ((hM.const_mul (1 / 2)).const_sub ((1 / 2) * ∫ x, ψ x)).sub
        ((hA 0 1).sub (hA 1 0))
      have h2 : HasDerivAt Φ _ r := h1.congr_of_eventuallyEq (Eventually.of_forall hval)
      refine h2.congr_deriv ?_
      have h3 := (X r).heatPair_curl hψ hψc
      change (X r).heatPair 1 (d 0) - (X r).heatPair 0 (d 1) =
        ∫ x, (d 0 x * (X r).current 0 x + d 1 x * (X r).current 1 x) at h3
      change -(1 / 2 * (2 * ∫ x, (d 0 x * (X r).current 0 x + d 1 x * (X r).current 1 x))) -
        ((X r).heatPair 0 (d 1) - (X r).heatPair 1 (d 0)) = 0
      linear_combination h3
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope Φ (fun _ => 0) h0 (hcont.mono hsub)
      (fun s hs => hder s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have h4 := (div_eq_zero_iff.1 hc.symm).resolve_right (by rw [sub_zero]; exact h0.ne')
    exact sub_eq_zero.1 h4
  exact ae_eq_of_integral_contDiff_smul_eq (hGl t) (hGl 0) fun ψ hψ hψc => by
    simpa only [smul_eq_mul] using key ψ hψ hψc

end Magnetic
