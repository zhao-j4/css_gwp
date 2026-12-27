module

public import css_gwp.Magnetic.Heat.HeatOp

/-!
# Quantitative bounds for `e^{tΔ}`: `L^q → L^∞`, `L^σ → L^p`

All estimates go through the positive operator `heatL t g x = ∫⁻ G_t(x - y) g(y) dy`. The time
exponents are written with `(q⁻¹).toReal = 1/q` (which is `0` for `q = ⊤`); the constants are
`1` for `e^{tΔ}` and `2` for `∂_j e^{tΔ}`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Magnetic.Heat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F} {g : Plane → ℝ≥0∞}

theorem measurable_ofReal_heatKernel_sub (t : ℝ) (x : Plane) :
    Measurable (fun y => ENNReal.ofReal (heatKernel t (x - y))) :=
  ((continuous_heatKernel t).comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal

theorem aemeasurable_heatL_integrand (t : ℝ) (hg : AEMeasurable g volume) :
    AEMeasurable (fun q : Plane × Plane => ENNReal.ofReal (heatKernel t (q.1 - q.2)) * g q.2)
      (volume.prod volume) :=
  (((continuous_heatKernel t).comp
    (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal.aemeasurable).mul hg.comp_snd

theorem aemeasurable_heatL (t : ℝ) (hg : AEMeasurable g volume) :
    AEMeasurable (heatL t g) volume :=
  (aemeasurable_heatL_integrand t hg).lintegral_prod_right'

theorem heatL_mono (t : ℝ) {g g' : Plane → ℝ≥0∞} (h : ∀ᵐ y, g y ≤ g' y) (x : Plane) :
    heatL t g x ≤ heatL t g' x :=
  lintegral_mono_ae (h.mono fun _ hy => mul_le_mul_right hy _)

/-- `e^{tΔ}` preserves the integral of nonnegative functions. -/
theorem lintegral_heatL {t : ℝ} (ht : 0 < t) (hg : AEMeasurable g volume) :
    ∫⁻ x, heatL t g x = ∫⁻ y, g y := by
  unfold heatL
  rw [lintegral_lintegral_swap (aemeasurable_heatL_integrand t hg)]
  refine lintegral_congr fun y => ?_
  have hm : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel t (x - y))) :=
    ((continuous_heatKernel t).comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [lintegral_mul_const _ hm, lintegral_heatKernel_sub_right ht, one_mul]

theorem heatL_le_of_ae_le {t : ℝ} (ht : 0 < t) {K : ℝ≥0∞} (h : ∀ᵐ y, g y ≤ K) (x : Plane) :
    heatL t g x ≤ K := by
  refine (heatL_mono t h x).trans_eq ?_
  unfold heatL
  rw [lintegral_mul_const _ (measurable_ofReal_heatKernel_sub t x), lintegral_heatKernel_sub ht,
    one_mul]

/-- Jensen: `(e^{tΔ} g)^σ ≤ e^{tΔ} (g^σ)` for `σ ≥ 1`. -/
theorem rpow_heatL_le {t : ℝ} (ht : 0 < t) (hg : AEMeasurable g volume) {σ : ℝ} (hσ : 1 ≤ σ)
    (x : Plane) : heatL t g x ^ σ ≤ heatL t (fun y => g y ^ σ) x := by
  rcases hσ.eq_or_lt with rfl | hσ1
  · simp
  have hσ0 : 0 < σ := zero_lt_one.trans hσ1
  set w : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (heatKernel t (x - y)) with hw
  have hwm : Measurable w := measurable_ofReal_heatKernel_sub t x
  set μ : Measure Plane := volume.withDensity w with hμ
  have hμg : AEMeasurable g μ := hg.mono_ac (withDensity_absolutelyContinuous _ _)
  have hcv : ∀ h : Plane → ℝ≥0∞, AEMeasurable h volume → ∫⁻ y, h y ∂μ = heatL t h x :=
    fun h hh => lintegral_withDensity_eq_lintegral_mul₀ hwm.aemeasurable hh
  have h1 : ∫⁻ _, (1 : ℝ≥0∞) ∂μ = 1 := by
    rw [hcv _ aemeasurable_const]
    simp only [heatL, mul_one]
    exact lintegral_heatKernel_sub ht x
  have hpq : σ.HolderConjugate (Real.conjExponent σ) := Real.HolderConjugate.conjExponent hσ1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hμg (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, h1] at h
  rw [hcv _ hg, hcv _ (hg.pow_const σ)] at h
  refine (ENNReal.rpow_le_rpow h hσ0.le).trans_eq ?_
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hσ0.ne', ENNReal.rpow_one]

/-! ### Pointwise bounds -/

theorem enorm_heat_le (t : ℝ) (ht : 0 ≤ t) (f : Plane → F) (x : Plane) :
    ‖heat t f x‖ₑ ≤ heatL t (fun y => ‖f y‖ₑ) x := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [eNorm_smul, Real.eNorm_of_nonneg (heatKernel_nonneg ht _)]

theorem enorm_dheat_le {t : ℝ} (ht : 0 < t) (j : Fin 2) (f : Plane → F) (x : Plane) :
    ‖dheat j t f x‖ₑ ≤
      ENNReal.ofReal (2 * t ^ (-(1 / 2) : ℝ)) * heatL (2 * t) (fun y => ‖f y‖ₑ) x := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  unfold heatL
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [eNorm_smul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  gcongr
  rw [Real.norm_eq_abs, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  exact abs_dHeatKernel_le ht j _

theorem enorm_fderiv_heat_le [CompleteSpace F] (hf : HeatAdm f) {t : ℝ} (ht : 0 < t)
    (j : Fin 2) (x : Plane) : ‖fderiv ℝ (heat t f) x (e j)‖ₑ ≤
      ENNReal.ofReal (2 * t ^ (-(1 / 2) : ℝ)) * heatL (2 * t) (fun y => ‖f y‖ₑ) x := by
  rw [fderiv_heat_apply hf ht]
  exact enorm_dheat_le ht j f x

/-- `L^q → L^∞` for the positive operator: `e^{tΔ}|f| ≤ t^{-1/q} ‖f‖_q`. -/
theorem heatL_enorm_le_eLpNorm {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hf : AEStronglyMeasurable f volume) (x : Plane) :
    heatL t (fun y => ‖f y‖ₑ) x ≤
      ENNReal.ofReal (t ^ (-(q⁻¹).toReal)) * eLpNorm f q volume := by
  have : ENNReal.HolderConjugate (ENNReal.conjExponent q) q :=
    have := ENNReal.HolderConjugate.conjExponent hq
    ENNReal.HolderConjugate.symm
  set q' := ENNReal.conjExponent q with hq'
  have hq'1 : 1 ≤ q' := by rw [hq', ENNReal.conjExponent]; exact le_self_add
  have hG : AEStronglyMeasurable (fun y => heatKernel t (x - y)) volume :=
    ((continuous_heatKernel t).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have h1 : heatL t (fun y => ‖f y‖ₑ) x
      = eLpNorm ((fun y => heatKernel t (x - y)) • f) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hG.smul hf)]
    refine lintegral_congr fun y => ?_
    rw [Pi.smul_apply', eNorm_smul, Real.eNorm_of_nonneg (heatKernel_nonneg ht.le _)]
  rw [h1]
  refine (eLpNorm_smul_le_mul_eLpNorm (p := q') (q := q) (r := 1) hG hf).trans ?_
  refine mul_le_mul_left ?_ _
  have h2 : eLpNorm (fun y => heatKernel t (x - y)) q' volume
      = eLpNorm (heatKernel t) q' volume :=
    eLpNorm_comp_measurePreserving (continuous_heatKernel t).aestronglyMeasurable
      (volume.measurePreserving_sub_left x)
  rw [h2]
  refine (eLpNorm_heatKernel_le ht hq'1).trans (le_of_eq ?_)
  have h3 : (q'⁻¹).toReal + (q⁻¹).toReal = 1 := by
    have h4 : q'⁻¹ + q⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one q' q
    have h5 : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hq).ne'
    have h6 : q'⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hq'1).ne'
    rw [← ENNReal.toReal_add h6 h5, h4, ENNReal.toReal_one]
  rw [show (1 : ℝ) - (q'⁻¹).toReal = (q⁻¹).toReal by linarith]

/-- `‖e^{tΔ} f‖_∞ ≤ t^{-1/q} ‖f‖_q`, pointwise. -/
theorem enorm_heat_le_eLpNorm {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hf : AEStronglyMeasurable f volume) (x : Plane) :
    ‖heat t f x‖ₑ ≤ ENNReal.ofReal (t ^ (-(q⁻¹).toReal)) * eLpNorm f q volume :=
  (enorm_heat_le t ht.le f x).trans (heatL_enorm_le_eLpNorm ht hq hf x)

theorem norm_heat_le_of_memLp {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hf : MemLp f q volume) (x : Plane) :
    ‖heat t f x‖ ≤ t ^ (-(q⁻¹).toReal) * (eLpNorm f q volume).toReal := by
  have h := enorm_heat_le_eLpNorm ht hq hf.aestronglyMeasurable x
  have htop : eLpNorm f q volume ≠ ⊤ :=
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq).ne').1 hf).ne
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) h
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this

private lemma rpow_two_mul_le {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    (2 * t) ^ (-a) ≤ t ^ (-a) :=
  Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)

private lemma ofReal_deriv_const_mul {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) {N H : ℝ≥0∞}
    (h : H ≤ ENNReal.ofReal ((2 * t) ^ (-a)) * N) :
    ENNReal.ofReal (2 * t ^ (-(1 / 2) : ℝ)) * H
      ≤ ENNReal.ofReal (2 * t ^ (-(1 / 2) - a)) * N := by
  refine (mul_le_mul_right (h.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (rpow_two_mul_le ht ha)) _)) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), sub_eq_add_neg (-(1 / 2) : ℝ),
    Real.rpow_add ht, mul_assoc 2]

/-- `‖∂_j e^{tΔ} f‖_∞ ≤ 2 t^{-1/2-1/q} ‖f‖_q`, pointwise. -/
theorem enorm_fderiv_heat_le_eLpNorm [CompleteSpace F] {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hf : MemLp f q volume) (j : Fin 2) (x : Plane) :
    ‖fderiv ℝ (heat t f) x (e j)‖ₑ ≤
      ENNReal.ofReal (2 * t ^ (-(1 / 2) - (q⁻¹).toReal)) * eLpNorm f q volume :=
  (enorm_fderiv_heat_le (heatAdm_of_memLp hq hf) ht j x).trans
    (ofReal_deriv_const_mul ht ENNReal.toReal_nonneg
      (heatL_enorm_le_eLpNorm (by positivity) hq hf.aestronglyMeasurable x))

theorem norm_fderiv_heat_le_of_memLp [CompleteSpace F] {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hf : MemLp f q volume) (j : Fin 2) (x : Plane) :
    ‖fderiv ℝ (heat t f) x (e j)‖ ≤
      2 * t ^ (-(1 / 2) - (q⁻¹).toReal) * (eLpNorm f q volume).toReal := by
  have h := enorm_fderiv_heat_le_eLpNorm ht hq hf j x
  have htop : eLpNorm f q volume ≠ ⊤ :=
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq).ne').1 hf).ne
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) h
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this

/-- Maximum principle: `‖e^{tΔ} f‖_∞ ≤ ‖f‖_∞`. -/
theorem norm_heat_le_of_bound {t : ℝ} (ht : 0 < t) {K : ℝ} (hK : ∀ᵐ y, ‖f y‖ ≤ K)
    (x : Plane) : ‖heat t f x‖ ≤ K := by
  have hK0 : 0 ≤ K := by
    obtain ⟨y, hy⟩ := hK.exists
    exact (norm_nonneg _).trans hy
  have h : ‖heat t f x‖ₑ ≤ ENNReal.ofReal K :=
    (enorm_heat_le t ht.le f x).trans (heatL_le_of_ae_le ht
      (hK.mono fun y hy => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hy) x)
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hK0] at h

theorem norm_fderiv_heat_le_of_bound [CompleteSpace F] (hf : AEStronglyMeasurable f volume)
    {t : ℝ} (ht : 0 < t) {K : ℝ} (hK : ∀ᵐ y, ‖f y‖ ≤ K) (j : Fin 2) (x : Plane) :
    ‖fderiv ℝ (heat t f) x (e j)‖ ≤ 2 * t ^ (-(1 / 2) : ℝ) * K := by
  have hK0 : 0 ≤ K := by
    obtain ⟨y, hy⟩ := hK.exists
    exact (norm_nonneg _).trans hy
  have h : ‖fderiv ℝ (heat t f) x (e j)‖ₑ ≤ ENNReal.ofReal (2 * t ^ (-(1 / 2) : ℝ) * K) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (enorm_fderiv_heat_le (heatAdm_of_bound hf hK) ht j x).trans (mul_le_mul_right
      (heatL_le_of_ae_le (by positivity) (hK.mono fun y hy => by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hy) x) _)
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h

/-! ### `L^σ → L^p` -/

/-- Core `L^σ → L^p` bound for a function dominated by `c · e^{tΔ}|f|`. -/
theorem eLpNorm_le_of_enorm_le_heatL {G : Type*} [NormedAddCommGroup G] {h : Plane → G}
    (hh : AEStronglyMeasurable h volume) (hf : AEStronglyMeasurable f volume) {t : ℝ}
    (ht : 0 < t) {σ p : ℝ≥0∞} (hσ : 1 ≤ σ) (hσp : σ ≤ p) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hb : ∀ x, ‖h x‖ₑ ≤ c * heatL t (fun y => ‖f y‖ₑ) x) :
    eLpNorm h p volume ≤
      c * (ENNReal.ofReal (t ^ (-((σ⁻¹).toReal - (p⁻¹).toReal))) * eLpNorm f σ volume) := by
  have hσ0 : σ ≠ 0 := (zero_lt_one.trans_le hσ).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (hσ.trans hσp)).ne'
  by_cases hpt : p = ⊤
  · subst hpt
    rw [eLpNorm_exponent_top hh, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]
    exact essSup_le_of_ae_le _ (Eventually.of_forall fun x =>
      (hb x).trans (mul_le_mul_right (heatL_enorm_le_eLpNorm ht hσ hf x) c))
  have hσt : σ ≠ ⊤ := ne_top_of_le_ne_top hpt hσp
  set s := σ.toReal with hs
  set r := p.toReal with hr
  have hs1 : 1 ≤ s := by simpa [hs] using ENNReal.toReal_mono hσt hσ
  have hsr : s ≤ r := ENNReal.toReal_mono hpt hσp
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hr0 : 0 < r := hs0.trans_le hsr
  set g : Plane → ℝ≥0∞ := fun y => ‖f y‖ₑ with hg
  have hgm : AEMeasurable g volume := hf.eNorm
  set N := eLpNorm f σ volume with hN
  have hN' : N = (∫⁻ y, g y ^ s) ^ (1 / s) := eLpNorm_eq_lintegral_rpow_eNorm_toReal hσ0 hσt hf
  have hNs : ∫⁻ y, g y ^ s = N ^ s := by
    rw [hN', ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
  have key : (∫⁻ x, heatL t g x ^ r) ^ (1 / r)
      ≤ ENNReal.ofReal (t ^ (-((σ⁻¹).toReal - (p⁻¹).toReal))) * N := by
    have hpos : 0 < t ^ (-((σ⁻¹).toReal - (p⁻¹).toReal)) := by positivity
    by_cases hNt : N = ⊤
    · rw [hNt, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
      exact le_top
    set B : ℝ≥0∞ := ENNReal.ofReal (t ^ (-(1 / s))) * N with hB
    have hBx : ∀ x, heatL t g x ≤ B := fun x => by
      have h1 := heatL_enorm_le_eLpNorm ht hσ hf x
      rwa [ENNReal.toReal_inv, ← hs, inv_eq_one_div] at h1
    have h1 : ∫⁻ x, heatL t g x ^ r ≤ B ^ (r - s) * N ^ s := by
      have h2 : ∀ x, heatL t g x ^ r ≤ B ^ (r - s) * heatL t (fun y => g y ^ s) x := by
        intro x
        conv_lhs => rw [show r = (r - s) + s by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hsr) hs0.le]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (hBx x) (sub_nonneg.2 hsr))
          (rpow_heatL_le ht hgm hs1 x)
      refine (lintegral_mono h2).trans_eq ?_
      have hBt : B ^ (r - s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hsr)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNt)
      rw [lintegral_const_mul' _ _ hBt, lintegral_heatL ht (hgm.pow_const s), hNs]
    refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
    rw [hB, ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 hsr), mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hsr) hs0.le, sub_add_cancel,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / r), ← ENNReal.rpow_mul N,
      mul_one_div_cancel hr0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.2 hsr),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le, ENNReal.toReal_inv, ENNReal.toReal_inv, ← hs, ← hr]
    congr 3
    field_simp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hh, ← hr]
  have h3 : ∫⁻ x, ‖h x‖ₑ ^ r ≤ c ^ r * ∫⁻ x, heatL t g x ^ r := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0.le hc)]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    exact ENNReal.rpow_le_rpow (hb x) hr0.le
  refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / r), ← ENNReal.rpow_mul,
    mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  exact mul_le_mul_right key c

private lemma inv_toReal_sub_nonneg {σ p : ℝ≥0∞} (hσ : 1 ≤ σ) (hσp : σ ≤ p) :
    0 ≤ (σ⁻¹).toReal - (p⁻¹).toReal :=
  sub_nonneg.2 (ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hσ).ne')
    (ENNReal.inv_le_inv.2 hσp))

/-- **`L^σ → L^p`**: `‖e^{tΔ} f‖_p ≤ t^{-(1/σ - 1/p)} ‖f‖_σ` for `1 ≤ σ ≤ p ≤ ∞`. -/
theorem eLpNorm_heat_le [CompleteSpace F] (hf : AEStronglyMeasurable f volume) {t : ℝ}
    (ht : 0 < t) {σ p : ℝ≥0∞} (hσ : 1 ≤ σ) (hσp : σ ≤ p) :
    eLpNorm (heat t f) p volume ≤
      ENNReal.ofReal (t ^ (-((σ⁻¹).toReal - (p⁻¹).toReal))) * eLpNorm f σ volume := by
  have hσ0 : σ ≠ 0 := (zero_lt_one.trans_le hσ).ne'
  by_cases hN : eLpNorm f σ volume = ⊤
  · rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hm : MemLp f σ volume := (memLp_iff_eLpNorm_of_ne_zero hσ0).2 (lt_top_iff_ne_top.2 hN)
  have h := eLpNorm_le_of_enorm_le_heatL (h := heat t f)
    (continuous_heat (heatAdm_of_memLp hσ hm) ht).aestronglyMeasurable hf ht hσ hσp
    ENNReal.one_ne_top (fun x => by rw [one_mul]; exact enorm_heat_le t ht.le f x)
  rwa [one_mul] at h

theorem eLpNorm_heat_le_self [CompleteSpace F] (hf : AEStronglyMeasurable f volume) {t : ℝ}
    (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (heat t f) p volume ≤ eLpNorm f p volume := by
  simpa using eLpNorm_heat_le hf ht hp le_rfl

theorem memLp_heat [CompleteSpace F] {t : ℝ} (ht : 0 < t) {σ p : ℝ≥0∞} (hσ : 1 ≤ σ)
    (hσp : σ ≤ p) (hf : MemLp f σ volume) : MemLp (heat t f) p volume := by
  have hσ0 : σ ≠ 0 := (zero_lt_one.trans_le hσ).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (hσ.trans hσp)).ne']
  exact (eLpNorm_heat_le hf.aestronglyMeasurable ht hσ hσp).trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top ((memLp_iff_eLpNorm_of_ne_zero hσ0).1 hf))

/-- **`L^σ → L^p` for the gradient**:
`‖∂_j e^{tΔ} f‖_p ≤ 2 t^{-1/2-(1/σ - 1/p)} ‖f‖_σ` for `1 ≤ σ ≤ p ≤ ∞`. -/
theorem eLpNorm_fderiv_heat_le [CompleteSpace F] (hf : AEStronglyMeasurable f volume) {t : ℝ}
    (ht : 0 < t) {σ p : ℝ≥0∞} (hσ : 1 ≤ σ) (hσp : σ ≤ p) (j : Fin 2) :
    eLpNorm (fun x => fderiv ℝ (heat t f) x (e j)) p volume ≤
      ENNReal.ofReal (2 * t ^ (-(1 / 2) - ((σ⁻¹).toReal - (p⁻¹).toReal)))
        * eLpNorm f σ volume := by
  have hσ0 : σ ≠ 0 := (zero_lt_one.trans_le hσ).ne'
  by_cases hN : eLpNorm f σ volume = ⊤
  · rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hm : MemLp f σ volume := (memLp_iff_eLpNorm_of_ne_zero hσ0).2 (lt_top_iff_ne_top.2 hN)
  have hadm := heatAdm_of_memLp hσ hm
  have h2 : 0 < 2 * t := by positivity
  have hmeas : AEStronglyMeasurable (fun x => fderiv ℝ (heat t f) x (e j)) volume :=
    (continuous_dheat hadm j ht).aestronglyMeasurable.congr
      (Eventually.of_forall fun x => (fderiv_heat_apply hadm ht x j).symm)
  refine (eLpNorm_le_of_enorm_le_heatL hmeas hf h2 hσ hσp ENNReal.ofReal_ne_top
    (fun x => enorm_fderiv_heat_le hadm ht j x)).trans ?_
  exact ofReal_deriv_const_mul ht (inv_toReal_sub_nonneg hσ hσp) le_rfl

end Magnetic.Heat
