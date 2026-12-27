module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Analysis.MagneticJet
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The integral identity behind the magnetic Bethuel–Smets inequality

Paper, §2.3: for `w = 𝐃_j Φ` one integrates `∂_j (conj w Φ |w|²)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The integral identity behind Bethuel–Smets, for one direction:
`‖w‖₄ ≤ 2 ‖Φ‖_∞^{1/2} ‖𝐃_j w‖₂^{1/2}` if `w = 𝐃_j Φ`. -/
lemma eLpNorm_four_le {A : Plane → Plane →L[ℝ] ℝ} (hA : MemLpLoc A 2) {j : Fin 2}
    {Φ w Dw : Plane → ℂ} (hΦ : HasWeakCovD univ A (e j) Φ w) (hw : HasWeakCovD univ A (e j) w Dw)
    (hΦt : MemLp Φ ⊤) (hw2 : MemLp w 2) (hw4 : MemLp w 4) (hD : MemLp Dw 2) :
    eLpNorm w 4 volume ≤
      2 * eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) * eLpNorm Dw 2 volume ^ (1 / 2 : ℝ) := by
  set M : ℝ := (eLpNorm Φ ⊤ volume).toReal with hMdef
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hMb : ∀ᵐ x, ‖Φ x‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := Φ) (μ := volume)] with x hx
    rw [← eLpNorm_exponent_top hΦt.aestronglyMeasurable] at hx
    have := ENNReal.toReal_mono hΦt.eLpNorm_ne_top hx
    rwa [toReal_eNorm] at this
  have hΦ4 : MemLpLoc Φ 4 := fun K hK => by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (hΦt.restrict K).mono_exponent le_top
  have hp1 := covariant_product_rule (memLpLoc_apply hA (e j)) hw hΦ (memLpLoc_of_memLp hw4) hΦ4
    (memLpLoc_of_memLp hD) (memLpLoc_of_memLp hw2)
  have hp2 := covariant_product_rule (memLpLoc_apply hA (e j)) hw hw (memLpLoc_of_memLp hw4)
    (memLpLoc_of_memLp hw4) (memLpLoc_of_memLp hD) (memLpLoc_of_memLp hD)
  set sq : Plane → ℝ := fun x => ‖w x‖ * ‖w x‖ with hsq
  have sq2 : MemLp sq 2 := memLp_norm_mul_norm_44 hw4 hw4
  have I1 : Integrable fun x => ‖w x‖ * sq x := by
    have h := integrable_norm_mul_norm_22 hw2 sq2
    exact h.congr (Eventually.of_forall fun x => by
      simp only [Real.norm_of_nonneg (show 0 ≤ sq x by positivity)])
  have I2 : Integrable fun x => ‖Dw x‖ * sq x := by
    have h := integrable_norm_mul_norm_22 hD sq2
    exact h.congr (Eventually.of_forall fun x => by
      simp only [Real.norm_of_nonneg (show 0 ≤ sq x by positivity)])
  have I4 : Integrable fun x => sq x * sq x := sq2.integrable_mul sq2
  have mΦ := hΦt.aestronglyMeasurable
  have mw := hw2.aestronglyMeasurable
  have mD := hD.aestronglyMeasurable
  have mcw : AEStronglyMeasurable (fun x => conj (w x)) volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable mw
  have mcD : AEStronglyMeasurable (fun x => conj (Dw x)) volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable mD
  set f : Plane → ℂ := fun x => conj (w x) * Φ x with hf
  set g : Plane → ℂ := fun x => conj (w x) * w x with hg
  set f' : Plane → ℂ := fun x => conj (Dw x) * Φ x + conj (w x) * w x with hf'
  set g' : Plane → ℂ := fun x => conj (Dw x) * w x + conj (w x) * Dw x with hg'
  have mf : AEStronglyMeasurable f volume := mcw.mul mΦ
  have mg : AEStronglyMeasurable g volume := mcw.mul mw
  have mf' : AEStronglyMeasurable f' volume := (mcD.mul mΦ).add (mcw.mul mw)
  have mg' : AEStronglyMeasurable g' volume := (mcD.mul mw).add (mcw.mul mD)
  have nf : ∀ᵐ x, ‖f x‖ ≤ M * ‖w x‖ := by
    filter_upwards [hMb] with x hx
    rw [hf]
    simp only [norm_mul, Complex.norm_conj]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have ng : ∀ x, ‖g x‖ = sq x := fun x => by simp only [hg, hsq, norm_mul, Complex.norm_conj]
  have nf' : ∀ᵐ x, ‖f' x‖ ≤ M * ‖Dw x‖ + sq x := by
    filter_upwards [hMb] with x hx
    refine (norm_add_le _ _).trans (add_le_add ?_ (ng x).le)
    rw [norm_mul, Complex.norm_conj, mul_comm M]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have ng' : ∀ x, ‖g' x‖ ≤ 2 * (‖Dw x‖ * ‖w x‖) := fun x => by
    refine (norm_add_le _ _).trans_eq ?_
    simp only [norm_mul, Complex.norm_conj]
    ring
  have b0 : Integrable fun x => ‖f x‖ * ‖g x‖ := by
    refine (I1.const_mul M).mono' (mf.norm.mul mg.norm) ?_
    filter_upwards [nf] with x hx
    rw [Real.norm_of_nonneg (by positivity), ng]
    exact (mul_le_mul_of_nonneg_right hx (show 0 ≤ sq x by positivity)).trans_eq (by ring)
  have b1 : Integrable fun x => ‖f' x‖ * ‖g x‖ := by
    refine ((I2.const_mul M).add I4).mono' (mf'.norm.mul mg.norm) ?_
    filter_upwards [nf'] with x hx
    rw [Real.norm_of_nonneg (by positivity), ng, Pi.add_apply]
    exact (mul_le_mul_of_nonneg_right hx (show 0 ≤ sq x by positivity)).trans_eq (by ring)
  have b2' : ∀ᵐ x, ‖f x‖ * ‖g' x‖ ≤ 2 * M * (‖Dw x‖ * sq x) := by
    filter_upwards [nf] with x hx
    refine (mul_le_mul hx (ng' x) (norm_nonneg _) (by positivity)).trans_eq ?_
    simp only [hsq]
    ring
  have b2 : Integrable fun x => ‖f x‖ * ‖g' x‖ := by
    refine (I2.const_mul (2 * M)).mono' (mf.norm.mul mg'.norm) ?_
    filter_upwards [b2'] with x hx
    rwa [Real.norm_of_nonneg (by positivity)]
  have hprod := HasWeakDeriv.bilin (ContinuousLinearMap.mul ℝ ℂ) isOpen_univ hp1 hp2
    (b0.locallyIntegrable.locallyIntegrableOn univ) (b1.locallyIntegrable.locallyIntegrableOn univ)
    (b2.locallyIntegrable.locallyIntegrableOn univ)
  have i0 : Integrable fun x => f x * g x :=
    b0.mono' (mf.mul mg) (Eventually.of_forall fun x => by rw [norm_mul])
  have i1 : Integrable fun x => f' x * g x :=
    b1.mono' (mf'.mul mg) (Eventually.of_forall fun x => by rw [norm_mul])
  have i2 : Integrable fun x => f x * g' x :=
    b2.mono' (mf.mul mg') (Eventually.of_forall fun x => by rw [norm_mul])
  have hz : ∫ x, (f' x * g x + f x * g' x) = 0 :=
    integral_eq_zero_of_hasWeakDeriv (f := fun x => f x * g x) hprod i0 (i1.add i2)
  set S : ℝ := ∫ x, sq x * sq x with hS
  set T : ℝ := ∫ x, ‖Dw x‖ ^ 2 with hT
  have hS0 : 0 ≤ S := integral_nonneg fun x => by positivity
  have hT0 : 0 ≤ T := integral_nonneg fun x => by positivity
  set R : Plane → ℂ := fun x => conj (Dw x) * Φ x * g x + f x * g' x with hR
  have hsplit : ∀ x, f' x * g x + f x * g' x = ((sq x * sq x : ℝ) : ℂ) + R x := by
    intro x
    have hgx : g x = ((sq x : ℝ) : ℂ) := by
      simp only [hg, hsq, RCLike.conj_mul, Complex.ofReal_mul, pow_two]
      rfl
    have hfx : f' x = conj (Dw x) * Φ x + g x := rfl
    simp only [hR, hfx, hgx, Complex.ofReal_mul]
    ring
  have nR : ∀ᵐ x, ‖R x‖ ≤ 3 * M * (‖Dw x‖ * sq x) := by
    filter_upwards [hMb, b2'] with x hx h2
    have h1 : ‖conj (Dw x) * Φ x * g x‖ ≤ M * (‖Dw x‖ * sq x) := by
      rw [norm_mul, norm_mul, Complex.norm_conj, ng, mul_comm M, mul_right_comm]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    rw [← norm_mul (f x)] at h2
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have iR : Integrable R :=
    (I2.const_mul (3 * M)).mono' (((mcD.mul mΦ).mul mg).add (mf.mul mg')) nR
  have hSR : (S : ℂ) = -∫ x, R x := by
    have iS : Integrable fun x => ((sq x * sq x : ℝ) : ℂ) := I4.ofReal
    rw [integral_congr_ae (Eventually.of_forall hsplit), integral_add iS iR,
      integral_complex_ofReal] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hS1 : S ≤ 3 * M * ∫ x, ‖Dw x‖ * sq x := by
    have h := congrArg (fun z : ℂ => ‖z‖) hSR
    simp only [norm_neg, Complex.norm_real, Real.norm_of_nonneg hS0] at h
    rw [h, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (I2.const_mul _) nR
  have hCS : ∫ x, ‖Dw x‖ * sq x ≤ √T * √S := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
      (f := fun x => ‖Dw x‖) (g := sq) (Eventually.of_forall fun x => norm_nonneg _)
      (Eventually.of_forall fun x => by positivity)
      (by rw [ENNReal.ofReal_ofNat]; exact hD.norm) (by rw [ENNReal.ofReal_ofNat]; exact sq2)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    refine h.trans_eq ?_
    rw [hS, hT]
    congr 2
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [pow_two])
  have hS2 : √S ≤ 3 * M * √T := by
    have h := hS1.trans (mul_le_mul_of_nonneg_left hCS (by positivity))
    rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    refine le_of_mul_le_mul_right ?_ h0
    rw [Real.mul_self_sqrt hS0]
    exact h.trans_eq (by ring)
  have e4 : eLpNorm w 4 volume = ENNReal.ofReal (√(√S)) := by
    rw [hw4.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hS0]
    have : ∫ x, ‖w x‖ ^ ENNReal.toReal 4 = S := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ENNReal.toReal_ofNat, hsq]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [this]
    norm_num
  have e2 : eLpNorm Dw 2 volume = ENNReal.ofReal (√T) := by
    rw [hD.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hT, one_div]
  have eM : eLpNorm Φ ⊤ volume = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal hΦt.eLpNorm_ne_top).symm
  rw [e4, e2, eM, ENNReal.ofReal_rpow_of_nonneg hM0 (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (Real.sqrt_le_sqrt hS2).trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 : √(3 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  gcongr

end Magnetic
