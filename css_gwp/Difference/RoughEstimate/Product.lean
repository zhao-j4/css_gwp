module

public import css_gwp.Difference.RoughEstimate.Average
public import css_gwp.Magnetic.Analysis.Ladyzhenskaya
public import css_gwp.Magnetic.Analysis.H1Density
import css_gwp.Magnetic.Analysis.SobolevH1

/-!
# A logarithmic product inequality on the plane

For `f ∈ L² ∩ L⁴` and `h ∈ H¹` and `0 < ε ≤ 2`,
`‖f h‖₂ ≤ C (‖f‖₂ (‖h‖₂ + √(1 + log(2/ε)) ‖∇h‖₂) + ‖f‖₄ √ε ‖∇h‖₂)`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

public noncomputable section

namespace Magnetic.RoughC

variable {h : Plane → ℂ}

/-- A bounded linear form on the plane is bounded by the sum of its two components. -/
lemma norm_le_two (L : Plane →L[ℝ] ℂ) : ‖L‖ ≤ ‖L (e 0)‖ + ‖L (e 1)‖ :=
  norm_le_partials L

/-- Cauchy–Schwarz for lower integrals. -/
lemma lintegral_mul_le_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ a, f a * g a ∂μ ≤
      (∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using h

/-- The `L²` norm as a square root. -/
lemma eLpNorm_two_eq_rpow {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : AEStronglyMeasurable f volume) :
    (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) = eLpNorm f 2 volume := by
  rw [← eLpNorm_two_sq hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The average at scale `2` is bounded by `‖h‖₂`. -/
lemma exists_enorm_avg_two_le : ∃ C : ℝ≥0, ∀ h : Plane → ℂ, Continuous h → ∀ x,
    ‖avg 2 h x‖ₑ ≤ C * eLpNorm h 2 volume := by
  have hρ2 : eLpNorm rho 2 volume ≠ ⊤ :=
    (rho_continuous.memLp_of_hasCompactSupport rho_compact).eLpNorm_lt_top.ne
  refine ⟨(eLpNorm rho 2 volume).toNNReal, fun h hh x => ?_⟩
  rw [ENNReal.coe_toNNReal hρ2]
  have hm : Measurable fun z : Plane => ‖h (x + (2 : ℝ) • z)‖ₑ :=
    (hh.comp (by fun_prop)).eNorm.measurable
  have h1 : ‖avg 2 h x‖ₑ ≤ ∫⁻ z, ‖rho z‖ₑ * ‖h (x + (2 : ℝ) • z)‖ₑ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
    rw [eNorm_smul]
  refine h1.trans ((lintegral_mul_le_two rho_continuous.eNorm.measurable.aemeasurable
    hm.aemeasurable).trans ?_)
  rw [eLpNorm_two_eq_rpow rho_continuous.aestronglyMeasurable]
  refine mul_le_mul_right ?_ _
  rw [← eLpNorm_two_eq_rpow hh.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have h2 : ∫⁻ z : Plane, ‖h (x + (2 : ℝ) • z)‖ₑ ^ 2 =
      ENNReal.ofReal (4⁻¹) * ∫⁻ y, ‖h y‖ₑ ^ 2 := by
    have hF : Measurable fun y : Plane => ‖h (x + y)‖ₑ ^ 2 :=
      ((hh.comp (continuous_const.add continuous_id)).eNorm.measurable).pow_const 2
    rw [← lintegral_add_left_eq_self (μ := (volume : Measure Plane)) (fun y => ‖h y‖ₑ ^ 2) x,
      ← lintegral_map hF (measurable_const_smul (2 : ℝ)),
      Measure.map_addHaar_smul (volume : Measure Plane) two_ne_zero, lintegral_smul_measure,
      finrank_euclideanSpace_fin, smul_eq_mul]
    norm_num
  rw [h2]
  calc _ ≤ 1 * ∫⁻ y, ‖h y‖ₑ ^ 2 :=
        mul_le_mul_left (ENNReal.ofReal_le_one.2 (by norm_num)) _
    _ = _ := one_mul _

/-- The difference of the averages at the scales `2` and `ε`, in terms of the radial weight. -/
lemma enorm_avg_two_sub_le (hh : ContDiff ℝ 1 h) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) (x : Plane) :
    ‖avg 2 h x - avg ε h x‖ₑ ≤
      ∫⁻ y, ‖fderiv ℝ h (x + y)‖ₑ * (‖y‖ₑ * radWeight ε y) := by
  have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hpt : ∀ z : Plane, ‖rho z • (h (x + (2 : ℝ) • z) - h (x + ε • z))‖ₑ ≤
      ∫⁻ t in Ioc ε 2, ENNReal.ofReal (rho z) * (‖fderiv ℝ h (x + t • z)‖ₑ * ‖z‖ₑ) := by
    intro z
    rw [enorm_rho_smul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    have hder : ∀ t : ℝ, HasDerivAt (fun t => h (x + t • z))
        (fderiv ℝ h (x + t • z) z) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => x + t • z) z t := by
        simpa using ((hasDerivAt_id t).smul_const z).const_add x
      exact (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1
    have hcont : Continuous fun t : ℝ => fderiv ℝ h (x + t • z) z :=
      (hd.comp (by fun_prop)).clm_apply continuous_const
    have e : h (x + (2 : ℝ) • z) - h (x + ε • z) =
        ∫ t in Ioc ε 2, fderiv ℝ h (x + t • z) z := by
      rw [← intervalIntegral.integral_of_le hε2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
          (hcont.intervalIntegrable _ _)]
    rw [e]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((fderiv ℝ h _).le_opNorm _)
  have e : avg 2 h x - avg ε h x =
      ∫ z, rho z • (h (x + (2 : ℝ) • z) - h (x + ε • z)) := by
    have h1 : ∀ t : ℝ, Integrable fun z => rho z • h (x + t • z) := fun t =>
      integrable_rho_smul (hh.continuous.comp (by fun_prop))
    simp only [smul_sub]
    rw [integral_sub (h1 2) (h1 ε)]
    rfl
  have hm2 : Measurable fun p : Plane × ℝ =>
      ENNReal.ofReal (rho p.1) * (‖fderiv ℝ h (x + p.2 • p.1)‖ₑ * ‖p.1‖ₑ) :=
    (rho_continuous.comp continuous_fst).measurable.ennreal_ofReal.mul
      (((hd.comp (by fun_prop)).eNorm.measurable).mul measurable_fst.eNorm)
  have hm3 : Measurable fun p : ℝ × Plane => ‖fderiv ℝ h (x + p.2)‖ₑ *
      (‖p.2‖ₑ * ENNReal.ofReal ((p.1 ^ 3)⁻¹ * rho (p.1⁻¹ • p.2))) :=
    ((hd.comp (by fun_prop)).eNorm.measurable).mul
      (measurable_snd.eNorm.mul measurable_radIntegrand)
  have hscale : ∀ t ∈ Ioc ε 2,
      ∫⁻ z, ENNReal.ofReal (rho z) * (‖fderiv ℝ h (x + t • z)‖ₑ * ‖z‖ₑ) =
        ∫⁻ y, ‖fderiv ℝ h (x + y)‖ₑ *
          (‖y‖ₑ * ENNReal.ofReal ((t ^ 3)⁻¹ * rho (t⁻¹ • y))) := by
    intro t ht
    have ht0 : 0 < t := hε.trans ht.1
    set F : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (rho (t⁻¹ • y)) *
      (‖fderiv ℝ h (x + y)‖ₑ * ‖t⁻¹ • y‖ₑ) with hF
    have hFm : Measurable F :=
      (rho_continuous.comp (continuous_const_smul _)).measurable.ennreal_ofReal.mul
        (((hd.comp (by fun_prop)).eNorm.measurable).mul
          (continuous_const_smul (t⁻¹)).eNorm.measurable)
    have h1 : ∫⁻ z, ENNReal.ofReal (rho z) * (‖fderiv ℝ h (x + t • z)‖ₑ * ‖z‖ₑ) =
        ∫⁻ z, F (t • z) := by
      refine lintegral_congr fun z => ?_
      simp only [hF, inv_smul_smul₀ ht0.ne']
    rw [h1, ← lintegral_map hFm (measurable_const_smul t),
      Measure.map_addHaar_smul (volume : Measure Plane) ht0.ne', lintegral_smul_measure,
      finrank_euclideanSpace_fin, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    have e1 : |(t ^ 2)⁻¹| = (t ^ 2)⁻¹ := abs_of_nonneg (by positivity)
    have e2 : ‖t⁻¹ • y‖ₑ = ENNReal.ofReal t⁻¹ * ‖y‖ₑ := by
      rw [eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 ht0.le)]
    have e3 : ENNReal.ofReal ((t ^ 3)⁻¹ * rho (t⁻¹ • y)) =
        ENNReal.ofReal (t ^ 2)⁻¹ * ENNReal.ofReal t⁻¹ * ENNReal.ofReal (rho (t⁻¹ • y)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    simp only [hF, e1, e2, e3]
    ring
  rw [e]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hpt).trans ?_)
  rw [lintegral_lintegral_swap hm2.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioc hscale,
    lintegral_lintegral_swap hm3.aemeasurable]
  refine lintegral_mono fun y => le_of_eq ?_
  have hm : Measurable fun r : ℝ => ENNReal.ofReal ((r ^ 3)⁻¹ * rho (r⁻¹ • y)) :=
    measurable_radIntegrand.comp (f := fun r : ℝ => (r, y)) measurable_prodMk_right
  rw [lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm]
  rfl

/-- The logarithmic `L^∞` bound for the average at scale `ε`. -/
lemma exists_enorm_avg_le : ∃ C : ℝ≥0, ∀ h : Plane → ℂ, ContDiff ℝ 1 h → ∀ ε : ℝ, 0 < ε →
    ε ≤ 2 → ∀ x, ‖avg ε h x‖ₑ ≤ C * (eLpNorm h 2 volume +
      ENNReal.ofReal (√(1 + Real.log (2 / ε))) * eLpNorm (fderiv ℝ h) 2 volume) := by
  obtain ⟨C, hC⟩ := exists_enorm_avg_two_le
  obtain ⟨M, hM0, hM⟩ := exists_rho_le
  set K : ℝ := √(M ^ 2 / 4 * (2 * Real.pi)) with hK
  refine ⟨C + K.toNNReal, fun h hh ε hε hε2 x => ?_⟩
  have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  set L := Real.log (2 / ε) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_div hε).2 hε2)
  have hdiff : ‖avg 2 h x - avg ε h x‖ₑ ≤
      ENNReal.ofReal K * ENNReal.ofReal (√(1 + L)) * eLpNorm (fderiv ℝ h) 2 volume := by
    have hm1 : AEMeasurable (fun y => ‖fderiv ℝ h (x + y)‖ₑ) (volume : Measure Plane) :=
      (hd.comp (continuous_const.add continuous_id)).eNorm.measurable.aemeasurable
    have hm2 : AEMeasurable (fun y => ‖y‖ₑ * radWeight ε y) (volume : Measure Plane) :=
      (measurable_eNorm.mul (measurable_radWeight ε)).aemeasurable
    refine (enorm_avg_two_sub_le hh hε hε2 x).trans ((lintegral_mul_le_two hm1 hm2).trans ?_)
    rw [lintegral_add_left_eq_self (μ := (volume : Measure Plane))
        (fun y => ‖fderiv ℝ h y‖ₑ ^ 2) x, eLpNorm_two_eq_rpow hd.aestronglyMeasurable, mul_comm,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine mul_le_mul_left ?_ _
    have hsq : (ENNReal.ofReal (K * √(1 + L))) ^ 2 =
        ENNReal.ofReal (M ^ 2 / 4 * (2 * Real.pi) * (1 + L)) := by
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, hK,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h1 : ∫⁻ y, (‖y‖ₑ * radWeight ε y) ^ 2 ≤ (ENNReal.ofReal (K * √(1 + L))) ^ 2 := by
      rw [hsq]
      refine (lintegral_radWeight_sq_le hM0 hM hε hε2).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc (M ^ 2 / 4)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hL]
      nlinarith [Real.pi_pos, hL0]
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)
  have e : avg ε h x = avg 2 h x - (avg 2 h x - avg ε h x) := by ring
  have hC' : ‖avg 2 h x‖ₑ ≤ C * eLpNorm h 2 volume := hC h hh.continuous x
  have hCle : (C : ℝ≥0∞) ≤ ((C + K.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast le_self_add
  have hKle : ENNReal.ofReal K ≤ ((C + K.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact le_add_self
  rw [e, mul_add, ← mul_assoc _ (ENNReal.ofReal _)]
  exact eNorm_sub_le.trans (add_le_add (hC'.trans (mul_le_mul_left hCle _))
    (hdiff.trans (mul_le_mul_left (mul_le_mul_left hKle _) _)))

/-- The product inequality for smooth compactly supported `h`. -/
lemma exists_product_smooth : ∃ C : ℝ≥0, ∀ (f h : Plane → ℂ), AEStronglyMeasurable f volume →
    ContDiff ℝ 1 h → HasCompactSupport h → ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
    eLpNorm (fun x => f x * h x) 2 volume ≤ C * (eLpNorm f 2 volume * (eLpNorm h 2 volume +
        ENNReal.ofReal (√(1 + Real.log (2 / ε))) * eLpNorm (fderiv ℝ h) 2 volume) +
      eLpNorm f 4 volume * ENNReal.ofReal (√ε) * eLpNorm (fderiv ℝ h) 2 volume) := by
  obtain ⟨C1, hC1⟩ := exists_enorm_avg_le
  obtain ⟨C2, hC2⟩ := ladyzhenskaya
  set K : ℝ≥0 := NNReal.sqrt (2 * C2) with hK
  refine ⟨C1 + K, fun f h hf hh hc ε hε hε2 => ?_⟩
  set r : Plane → ℂ := fun x => h x - avg ε h x with hr
  have hav := contDiff_avg hh hc ε
  have hrc : ContDiff ℝ 1 r := hh.sub hav
  have hrs : HasCompactSupport r := hc.sub (hasCompactSupport_avg hc ε)
  set G := eLpNorm (fderiv ℝ h) 2 volume with hG
  set B := eLpNorm h 2 volume + ENNReal.ofReal (√(1 + Real.log (2 / ε))) * G with hB
  have h1 : eLpNorm (fun x => f x * avg ε h x) 2 volume ≤ C1 * B * eLpNorm f 2 volume := by
    have hs : ∀ x, ‖f x * avg ε h x‖ₑ ≤ ((C1 : ℝ≥0∞) * B) * ‖f x‖ₑ := fun x => by
      rw [eNorm_mul, mul_comm]
      exact mul_le_mul_left (hC1 h hh ε hε hε2 x) _
    have hBtop : (C1 : ℝ≥0∞) * B ≠ ⊤ := by
      have h2 : eLpNorm h 2 volume ≠ ⊤ :=
        (hh.continuous.memLp_of_hasCompactSupport hc).eLpNorm_lt_top.ne
      have h3 : G ≠ ⊤ :=
        ((hh.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
          (hc.fderiv ℝ)).eLpNorm_lt_top.ne
      rw [hB]
      finiteness
    have hb : ∀ x, ‖f x * avg ε h x‖ ≤ ((C1 : ℝ≥0∞) * B).toReal * ‖f x‖ := fun x => by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top hBtop eNorm_ne_top) (hs x)
      rwa [ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm] at this
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hf.mul hav.continuous.aestronglyMeasurable) (Eventually.of_forall hb) 2).trans_eq ?_
    rw [ENNReal.ofReal_toReal hBtop]
  have h4 : eLpNorm r 4 volume ≤ K * ENNReal.ofReal (√ε) * G := by
    have hr2 : eLpNorm r 2 volume ≤ ENNReal.ofReal ε * G := eLpNorm_avg_sub_le hh hc hε.le
    have hd1 : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
    have hd2 : Continuous (fderiv ℝ (avg ε h)) := hav.continuous_fderiv one_ne_zero
    have hrd : eLpNorm (fun x => fderiv ℝ r x) 2 volume ≤ 2 * G := by
      have e : (fun x => fderiv ℝ r x) = fderiv ℝ h - fderiv ℝ (avg ε h) := by
        funext x
        exact fderiv_sub (hh.differentiable one_ne_zero x) (hav.differentiable one_ne_zero x)
      rw [e, two_mul]
      exact (eLpNorm_sub_le (by norm_num)).trans
        (add_le_add_right (eLpNorm_fderiv_avg_le hh hc ε) _)
    have h5 : eLpNorm r 4 volume ^ 2 ≤ (K * ENNReal.ofReal (√ε) * G) ^ 2 := by
      refine (hC2 r hrc hrs).trans ?_
      refine (mul_le_mul' (mul_le_mul_right hr2 _) hrd).trans_eq ?_
      have hK2 : (K : ℝ≥0∞) ^ 2 = 2 * C2 := by
        rw [← ENNReal.coe_pow, hK, NNReal.sq_sqrt, ENNReal.coe_mul, ENNReal.coe_ofNat]
      have he : ENNReal.ofReal (√ε) ^ 2 = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hε.le]
      rw [mul_pow, mul_pow, hK2, he]
      ring
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h5
  have h2 : eLpNorm (fun x => f x * r x) 2 volume ≤ eLpNorm f 4 volume * eLpNorm r 4 volume := by
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
    have e : (fun x => f x * r x) = r • f := by
      funext x
      exact mul_comm _ _
    rw [e, mul_comm]
    exact eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
      hrc.continuous.aestronglyMeasurable hf
  have hsum : eLpNorm (fun x => f x * h x) 2 volume ≤
      eLpNorm (fun x => f x * avg ε h x) 2 volume + eLpNorm (fun x => f x * r x) 2 volume := by
    have e : (fun x => f x * h x) =
        (fun x => f x * avg ε h x) + fun x => f x * r x := by
      funext x
      simp only [Pi.add_apply, hr]
      ring
    rw [e]
    exact eLpNorm_add_le (by norm_num)
  refine hsum.trans ((add_le_add h1 (h2.trans (mul_le_mul_right h4 _))).trans ?_)
  have hC1le : (C1 : ℝ≥0∞) ≤ ((C1 + K : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast le_self_add
  have hKle : (K : ℝ≥0∞) ≤ ((C1 + K : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast le_add_self
  rw [mul_add ((C1 + K : ℝ≥0) : ℝ≥0∞)]
  refine add_le_add ?_ ?_
  · calc (C1 : ℝ≥0∞) * B * eLpNorm f 2 volume = C1 * (eLpNorm f 2 volume * B) := by ring
      _ ≤ _ := mul_le_mul_left hC1le _
  · calc eLpNorm f 4 volume * (K * ENNReal.ofReal (√ε) * G) =
          K * (eLpNorm f 4 volume * ENNReal.ofReal (√ε) * G) := by ring
      _ ≤ _ := mul_le_mul_left hKle _

/-- The logarithmic product inequality for `h ∈ H¹(ℝ²)`. -/
theorem exists_product_le : ∃ C : ℝ≥0, ∀ (f h : Plane → ℂ) (g : Fin 2 → Plane → ℂ),
    MemLp f 2 volume → MemLp f 4 volume → MemLp h 2 volume → (∀ j, MemLp (g j) 2 volume) →
    (∀ j, HasWeakPartial j h (g j)) → ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
    eLpNorm (fun x => f x * h x) 2 volume ≤ C * (eLpNorm f 2 volume * (eLpNorm h 2 volume +
        ENNReal.ofReal (√(1 + Real.log (2 / ε))) * ∑ j, eLpNorm (g j) 2 volume) +
      eLpNorm f 4 volume * ENNReal.ofReal (√ε) * ∑ j, eLpNorm (g j) 2 volume) := by
  obtain ⟨C, hC⟩ := exists_product_smooth
  refine ⟨C, fun f h g hf2 hf4 hh hg hw ε hε hε2 => ?_⟩
  obtain ⟨v, hv, hvh, hvg⟩ := h1_density hh hg hw
  have hf := hf2.aestronglyMeasurable
  set s := ENNReal.ofReal (√(1 + Real.log (2 / ε))) with hs
  set a : ℕ → ℝ≥0∞ := fun n => eLpNorm (v n - h) 2 volume with ha
  set b : ℕ → ℝ≥0∞ := fun n =>
    ∑ j, eLpNorm (fun x => fderiv ℝ (v n) x (e j) - g j x) 2 volume with hb
  set F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ := fun x y =>
    C * (eLpNorm f 2 volume * ((eLpNorm h 2 volume + x) +
        s * ((∑ j, eLpNorm (g j) 2 volume) + y)) +
      eLpNorm f 4 volume * ENNReal.ofReal (√ε) * ((∑ j, eLpNorm (g j) 2 volume) + y)) with hF
  have hbn : ∀ n, eLpNorm (fun x => f x * v n x) 2 volume ≤ F (a n) (b n) := by
    intro n
    have hvc : ContDiff ℝ 1 (v n) := (hv n).1.of_le (by exact_mod_cast le_top)
    have hdc : Continuous (fderiv ℝ (v n)) := hvc.continuous_fderiv one_ne_zero
    have h1 : eLpNorm (v n) 2 volume ≤ eLpNorm h 2 volume + a n := by
      have e : v n = h + (v n - h) := by abel
      calc eLpNorm (v n) 2 volume = eLpNorm (h + (v n - h)) 2 volume := by rw [← e]
        _ ≤ _ := eLpNorm_add_le (by norm_num)
    have h2 : eLpNorm (fderiv ℝ (v n)) 2 volume ≤ (∑ j, eLpNorm (g j) 2 volume) + b n := by
      have hdj : ∀ j : Fin 2, Continuous fun x => fderiv ℝ (v n) x (e j) := fun j =>
        hdc.clm_apply continuous_const
      have h3 : eLpNorm (fderiv ℝ (v n)) 2 volume ≤
          ∑ j : Fin 2, eLpNorm (fun x => fderiv ℝ (v n) x (e j)) 2 volume := by
        rw [Fin.sum_univ_two]
        refine le_trans (eLpNorm_mono_real
          (g := (fun x => ‖fderiv ℝ (v n) x (e 0)‖) + fun x => ‖fderiv ℝ (v n) x (e 1)‖)
          hdc.aestronglyMeasurable fun x => norm_le_two _)
          ((eLpNorm_add_le (by norm_num)).trans_eq ?_)
        rw [eLpNorm_norm _ (hdj 0).aestronglyMeasurable,
          eLpNorm_norm _ (hdj 1).aestronglyMeasurable]
      refine h3.trans ?_
      rw [hb, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have e : (fun x => fderiv ℝ (v n) x (e j)) =
          g j + fun x => fderiv ℝ (v n) x (e j) - g j x := by
        funext x
        simp
      conv_lhs => rw [e]
      exact eLpNorm_add_le (by norm_num)
    refine (hC f (v n) hf hvc (hv n).2 ε hε hε2).trans ?_
    simp only [hF]
    gcongr
  have ha0 : Tendsto a atTop (𝓝 0) := hvh
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun j _ => hvg j
    rw [Finset.sum_const_zero] at this
    exact this
  have hlim : Tendsto (fun n => F (a n) (b n)) atTop (𝓝 (F 0 0)) := by
    have hsum : (∑ j, eLpNorm (g j) 2 volume) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ => (hg j).eLpNorm_lt_top.ne
    have h1 : Tendsto (fun n => eLpNorm h 2 volume + a n) atTop (𝓝 (eLpNorm h 2 volume + 0)) :=
      tendsto_const_nhds.add ha0
    have h2 : Tendsto (fun n => (∑ j, eLpNorm (g j) 2 volume) + b n) atTop
        (𝓝 ((∑ j, eLpNorm (g j) 2 volume) + 0)) := tendsto_const_nhds.add hb0
    have h3 : Tendsto (fun n => s * ((∑ j, eLpNorm (g j) 2 volume) + b n)) atTop
        (𝓝 (s * ((∑ j, eLpNorm (g j) 2 volume) + 0))) :=
      ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
    refine ENNReal.Tendsto.const_mul (Tendsto.add ?_ ?_) (Or.inr ENNReal.coe_ne_top)
    · exact ENNReal.Tendsto.const_mul (h1.add h3) (Or.inr hf2.eLpNorm_lt_top.ne)
    · exact ENNReal.Tendsto.const_mul h2
        (Or.inr (ENNReal.mul_ne_top hf4.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top))
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hvh).exists_seq_tendsto_ae
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (μ := (volume : Measure Plane))
    (f := fun k x => f x * v (ns k) x)
    (fun k => hf.mul (hv _).1.continuous.aestronglyMeasurable) (fun x => f x * h x)
    (hf.mul hh.aestronglyMeasurable) (hae.mono fun x hx => tendsto_const_nhds.mul hx)
  have hF0 : F 0 0 = C * (eLpNorm f 2 volume * (eLpNorm h 2 volume +
        s * ∑ j, eLpNorm (g j) 2 volume) +
      eLpNorm f 4 volume * ENNReal.ofReal (√ε) * ∑ j, eLpNorm (g j) 2 volume) := by
    simp only [hF, add_zero]
  rw [← hF0]
  refine hfatou.trans ?_
  calc _ ≤ atTop.liminf (fun k => F (a (ns k)) (b (ns k))) :=
        liminf_le_liminf (Eventually.of_forall fun k => hbn _)
    _ = F 0 0 := (hlim.comp hns.tendsto_atTop).liminf_eq

end Magnetic.RoughC
