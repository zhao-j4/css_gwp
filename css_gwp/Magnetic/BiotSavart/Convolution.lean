module

public import css_gwp.Magnetic.BiotSavart.Kernel
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Convolution with the Biot–Savart kernel on `L^r(ℝ²)`, `1 ≤ r < 2`

The kernel `newtonGrad k` is split into the part in the unit disc, which is in `L¹`, and the part
outside, which is in `L^σ` for every `σ > 2`. Young's inequality then gives: for `F ∈ L^r`,
`1 ≤ r < 2`, the convolution integrals converge absolutely a.e. and `gradInvLap k F` is the sum of
a function in `L^r` and a function in `L^m`, `m = 4r/(2-r)`. Fubini's theorem and the kernel
identities give the divergence and the curl of `(gradInvLap 0 F, gradInvLap 1 F)`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff Real

public section

namespace Magnetic

/-! ### Young's inequality -/

/-- **Young's inequality** for nonnegative functions on `ℝ²`, with constant one. -/
lemma lintegral_young_le {K F : Plane → ℝ≥0∞} (hK : Measurable K)
    (hF : AEMeasurable F) {σ r m : ℝ} (hσ : 1 ≤ σ) (hr : 1 ≤ r) (hm : 0 < m)
    (h : m⁻¹ = σ⁻¹ + r⁻¹ - 1) (hKf : ∫⁻ x, K x ^ σ ≠ ⊤) (hFf : ∫⁻ x, F x ^ r ≠ ⊤) :
    ∫⁻ x, (∫⁻ y, K (x - y) * F y) ^ m ≤
      (∫⁻ x, K x ^ σ) ^ (m / σ) * (∫⁻ x, F x ^ r) ^ (m / r) := by
  have hσ0 : 0 < σ := one_pos.trans_le hσ
  have hr0 : 0 < r := one_pos.trans_le hr
  set a : ℝ := σ⁻¹ - m⁻¹ with ha
  set b : ℝ := r⁻¹ - m⁻¹ with hb
  have ha0 : 0 ≤ a := by
    have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    rw [ha, h]; linarith
  have hb0 : 0 ≤ b := by
    have : σ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hσ
    rw [hb, h]; linarith
  have hm0 : 0 ≤ m⁻¹ := (inv_pos.2 hm).le
  have hsum : m⁻¹ + a + b = 1 := by rw [ha, hb, h]; ring
  set A := ∫⁻ x, K x ^ σ with hA
  set B := ∫⁻ x, F x ^ r with hB
  have hFy : AEMeasurable (fun q : Plane × Plane => F q.2) (volume.prod volume) := hF.comp_snd
  have hKxy : Measurable fun q : Plane × Plane => K (q.1 - q.2) := hK.comp measurable_sub
  have hjoint : AEMeasurable (fun q : Plane × Plane => K (q.1 - q.2) ^ σ * F q.2 ^ r)
      (volume.prod volume) := (hKxy.pow_const σ).aemeasurable.mul (hFy.pow_const r)
  have key : ∀ x, (∫⁻ y, K (x - y) * F y) ^ m
      ≤ (∫⁻ y, K (x - y) ^ σ * F y ^ r) * (A ^ (a * m) * B ^ (b * m)) := by
    intro x
    have hKx : Measurable fun y => K (x - y) := hK.comp (measurable_id.const_sub x)
    have hpt : ∀ y, K (x - y) * F y = (K (x - y) ^ σ * F y ^ r) ^ m⁻¹ *
        (K (x - y) ^ σ) ^ a * (F y ^ r) ^ b := by
      intro y
      rw [ENNReal.mul_rpow_of_nonneg _ _ hm0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have e1 : K (x - y) ^ (σ * m⁻¹) * K (x - y) ^ (σ * a) = K (x - y) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hσ0.le hm0) (mul_nonneg hσ0.le ha0)]
        have : σ * m⁻¹ + σ * a = 1 := by
          rw [ha]; field_simp; ring
        rw [this, ENNReal.rpow_one]
      have e2 : F y ^ (r * m⁻¹) * F y ^ (r * b) = F y := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr0.le hm0) (mul_nonneg hr0.le hb0)]
        have : r * m⁻¹ + r * b = 1 := by
          rw [hb]; field_simp; ring
        rw [this, ENNReal.rpow_one]
      calc K (x - y) * F y = (K (x - y) ^ (σ * m⁻¹) * K (x - y) ^ (σ * a)) *
            (F y ^ (r * m⁻¹) * F y ^ (r * b)) := by rw [e1, e2]
        _ = _ := by ring
    have hF1 : AEMeasurable (fun y => K (x - y) ^ σ * F y ^ r) :=
      (hKx.pow_const σ).aemeasurable.mul (hF.pow_const r)
    have h3 := ENNReal.lintegral_prod_norm_pow_le (μ := (volume : Measure Plane))
      (Finset.univ : Finset (Fin 3))
      (f := ![fun y => K (x - y) ^ σ * F y ^ r, fun y => K (x - y) ^ σ, fun y => F y ^ r])
      (p := ![m⁻¹, a, b])
      (fun i _ => by
        fin_cases i
        · exact hF1
        · exact (hKx.pow_const σ).aemeasurable
        · exact hF.pow_const r)
      (by simpa [Fin.sum_univ_three] using hsum)
      (fun i _ => by
        fin_cases i
        · exact hm0
        · exact ha0
        · exact hb0)
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h3
    have hAx : ∫⁻ y, K (x - y) ^ σ = A :=
      lintegral_sub_left_eq_self (fun z => K z ^ σ) x
    rw [hAx] at h3
    rw [lintegral_congr hpt]
    refine (ENNReal.rpow_le_rpow h3 hm.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hm.le, ENNReal.mul_rpow_of_nonneg _ _ hm.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ hm.ne',
      ENNReal.rpow_one, mul_assoc]
  have hC : A ^ (a * m) * B ^ (b * m) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (mul_nonneg ha0 hm.le) hKf)
      (ENNReal.rpow_ne_top_of_nonneg (mul_nonneg hb0 hm.le) hFf)
  refine (lintegral_mono key).trans_eq ?_
  rw [lintegral_mul_const' _ _ hC]
  have hswap : ∫⁻ x, ∫⁻ y, K (x - y) ^ σ * F y ^ r = A * B := by
    rw [lintegral_lintegral_swap hjoint]
    have : ∀ y, ∫⁻ x, K (x - y) ^ σ * F y ^ r = A * F y ^ r := by
      intro y
      rw [lintegral_mul_const _ (show Measurable fun x => K (x - y) ^ σ from
        (hK.comp (measurable_id.sub_const y)).pow_const σ),
        lintegral_sub_right_eq_self (fun z => K z ^ σ) y]
    rw [lintegral_congr this, lintegral_const_mul' _ _ hKf]
  have hA' : A * A ^ (a * m) = A ^ (m / σ) := by
    have e : m / σ = 1 + a * m := by
      rw [ha]; field_simp; ring
    rw [e, ENNReal.rpow_add_of_nonneg _ _ zero_le_one (mul_nonneg ha0 hm.le), ENNReal.rpow_one]
  have hB' : B * B ^ (b * m) = B ^ (m / r) := by
    have e : m / r = 1 + b * m := by
      rw [hb]; field_simp; ring
    rw [e, ENNReal.rpow_add_of_nonneg _ _ zero_le_one (mul_nonneg hb0 hm.le), ENNReal.rpow_one]
  rw [hswap, ← hA', ← hB']
  ring

/-- **Young's inequality** for nonnegative functions on `ℝ²`, in the form of finiteness: if
`K ∈ L^σ`, `F ∈ L^r` and `1/m = 1/σ + 1/r - 1 > 0`, then `K * F ∈ L^m`. -/
lemma lintegral_young_ne_top {K F : Plane → ℝ≥0∞} (hK : Measurable K) (hF : AEMeasurable F)
    {σ r m : ℝ} (hσ : 1 ≤ σ) (hr : 1 ≤ r) (hm : 0 < m) (h : m⁻¹ = σ⁻¹ + r⁻¹ - 1)
    (hKf : ∫⁻ x, K x ^ σ ≠ ⊤) (hFf : ∫⁻ x, F x ^ r ≠ ⊤) :
    ∫⁻ x, (∫⁻ y, K (x - y) * F y) ^ m ≠ ⊤ := by
  have hσ0 : 0 < σ := one_pos.trans_le hσ
  have hr0 : 0 < r := one_pos.trans_le hr
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hm.le hσ0.le) hKf)
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hm.le hr0.le) hFf))
    (lintegral_young_le hK hF hσ hr hm h hKf hFf)

/-- Young's inequality for the convolution of a real kernel `K ∈ L^σ` with `F ∈ L^r`: the
convolution integral converges absolutely a.e. and defines a function in `L^m`,
`1/m = 1/σ + 1/r - 1`. -/
lemma integrable_and_memLp_conv {K F : Plane → ℝ} (hK : Measurable K)
    (hF : AEStronglyMeasurable F volume) {σ r m : ℝ} (hσ : 1 ≤ σ) (hr : 1 ≤ r) (hm : 0 < m)
    (h : m⁻¹ = σ⁻¹ + r⁻¹ - 1) (hKf : ∫⁻ x, ‖K x‖ₑ ^ σ ≠ ⊤) (hFf : ∫⁻ x, ‖F x‖ₑ ^ r ≠ ⊤) :
    (∀ᵐ x, Integrable fun y => K (x - y) * F y) ∧
      MemLp (fun x => ∫ y, K (x - y) * F y) (ENNReal.ofReal m) volume := by
  have hY := lintegral_young_ne_top (K := fun x => ‖K x‖ₑ) (F := fun x => ‖F x‖ₑ) hK.eNorm
    hF.eNorm hσ hr hm h hKf hFf
  have hsub : Measurable fun q : Plane × Plane => K (q.1 - q.2) := hK.comp measurable_sub
  have hjoint : AEStronglyMeasurable (fun q : Plane × Plane => K (q.1 - q.2) * F q.2)
      (volume.prod volume) := hsub.aestronglyMeasurable.mul hF.comp_snd
  have hH : AEMeasurable (fun x => ∫⁻ y, ‖K (x - y)‖ₑ * ‖F y‖ₑ) := by
    have : AEMeasurable (fun q : Plane × Plane => ‖K (q.1 - q.2)‖ₑ * ‖F q.2‖ₑ)
        (volume.prod volume) := hsub.eNorm.aemeasurable.mul hF.comp_snd.eNorm
    exact this.lintegral_prod_right'
  have hfin : ∀ᵐ x, ∫⁻ y, ‖K (x - y)‖ₑ * ‖F y‖ₑ < ⊤ := by
    filter_upwards [ae_lt_top' (hH.pow_const m) hY] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos hm).1 hx
  refine ⟨?_, ?_⟩
  · filter_upwards [hfin] with x hx
    refine ⟨(hK.comp (measurable_id.const_sub x)).aestronglyMeasurable.mul hF, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simpa only [eNorm_mul] using hx
  · have hG : AEStronglyMeasurable (fun x => ∫ y, K (x - y) * F y) volume :=
      hjoint.integral_prod_right'
    have hm' : ENNReal.ofReal m ≠ 0 := by simpa using hm
    refine (memLp_iff_eLpNorm_of_pos (pos_iff_ne_zero.2 hm')).2
      ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hm' ENNReal.ofReal_ne_top hG).2 ?_)
    rw [ENNReal.toReal_ofReal hm.le]
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hY.lt_top
    refine ENNReal.rpow_le_rpow ?_ hm.le
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    simp only [eNorm_mul]

/-! ### The two parts of the Biot–Savart kernel -/

/-- The part of the Biot–Savart kernel in the unit disc. -/
noncomputable def nearGrad (k : Fin 2) : Plane → ℝ := (closedBall (0 : Plane) 1).indicator (newtonGrad k)

/-- The part of the Biot–Savart kernel outside the unit disc. -/
noncomputable def farGrad (k : Fin 2) : Plane → ℝ := (closedBall (0 : Plane) 1)ᶜ.indicator (newtonGrad k)

lemma nearGrad_add_farGrad (k : Fin 2) (z : Plane) :
    nearGrad k z + farGrad k z = newtonGrad k z :=
  indicator_self_add_compl_apply _ _ z

lemma measurable_nearGrad (k : Fin 2) : Measurable (nearGrad k) :=
  (measurable_newtonGrad k).indicator isClosed_closedBall.measurableSet

lemma measurable_farGrad (k : Fin 2) : Measurable (farGrad k) :=
  (measurable_newtonGrad k).indicator isClosed_closedBall.measurableSet.compl

lemma lintegral_nearGrad_ne_top (k : Fin 2) : ∫⁻ x, ‖nearGrad k x‖ₑ ^ (1 : ℝ) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := exists_integral_abs_newtonGrad_le k 1
  have h : Integrable (nearGrad k) := by
    refine (integrable_indicator_iff isClosed_closedBall.measurableSet).2 ?_
    simpa using (hC 0).1
  simpa only [ENNReal.rpow_one] using (hasFiniteIntegral_iff_eNorm.1 h.hasFiniteIntegral).ne

lemma lintegral_farGrad_ne_top (k : Fin 2) {σ : ℝ} (hσ : 2 < σ) :
    ∫⁻ x, ‖farGrad k x‖ₑ ^ σ ≠ ⊤ := by
  have hσ0 : 0 < σ := two_pos.trans hσ
  have hfin : ∫⁻ x : Plane, ENNReal.ofReal ((1 + ‖x‖) ^ (-σ)) < ⊤ :=
    finite_integral_one_add_norm (by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast hσ)
  refine ne_top_of_le_ne_top hfin.ne (lintegral_mono fun x => ?_)
  by_cases hx : x ∈ closedBall (0 : Plane) 1
  · rw [farGrad, indicator_of_notMem (Set.notMem_compl_iff.2 hx), eNorm_zero, ENNReal.zero_rpow_of_pos hσ0]
    exact zero_le
  have hx1 : 1 < ‖x‖ := by simpa using hx
  have hbd : ‖farGrad k x‖ ≤ (1 + ‖x‖)⁻¹ := by
    rw [farGrad, indicator_of_mem (by exact hx), Real.norm_eq_abs]
    refine (abs_newtonGrad_le k x).trans ?_
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have := Real.two_le_pi
    nlinarith only [this, hx1]
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hσ0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  exact Real.rpow_le_rpow (norm_nonneg _) hbd hσ0.le

/-! ### `gradInvLap` on `L^r`, `1 ≤ r < 2` -/

/-- For `F ∈ L^r`, `1 ≤ r < 2`, the integrals `newtonGrad k * F` converge absolutely a.e. and
`gradInvLap k F` is the sum of a function in `L^r` and a function in `L^m`, `m < ∞`. -/
theorem exists_gradInvLap_decomp {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r < 2) {F : Plane → ℝ}
    (hF : MemLp F r volume) (k : Fin 2) :
    (∀ᵐ x, Integrable fun y => newtonGrad k (x - y) * F y) ∧
      ∃ G₁ G₂ : Plane → ℝ, ∃ m : ℝ≥0∞, 1 ≤ m ∧ m ≠ ⊤ ∧ MemLp G₁ r volume ∧ MemLp G₂ m volume ∧
        gradInvLap k F =ᵐ[volume] fun x => G₁ x + G₂ x := by
  have hrt : r ≠ ⊤ := (hr.trans ENNReal.ofNat_lt_top).ne
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  set s := r.toReal with hs
  have hs1 : 1 ≤ s := by simpa using ENNReal.toReal_mono hrt hr1
  have hs2 : s < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hrt ENNReal.ofNat_ne_top).2 hr
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hsr : ENNReal.ofReal s = r := ENNReal.ofReal_toReal hrt
  have hFf : ∫⁻ x, ‖F x‖ₑ ^ s ≠ ⊤ :=
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hr0 hrt
      hF.aestronglyMeasurable).1 hF.eLpNorm_lt_top).ne
  have h2s : 0 < 2 - s := by linarith
  have h3s : 0 < 3 * s - 2 := by linarith
  set σ : ℝ := 4 * s / (3 * s - 2) with hσdef
  set m : ℝ := 4 * s / (2 - s) with hmdef
  have hσ2 : 2 < σ := by
    rw [hσdef, lt_div_iff₀ h3s]; linarith
  have hm1 : 1 ≤ m := by
    rw [hmdef, le_div_iff₀ h2s]; linarith
  have hm0 : 0 < m := one_pos.trans_le hm1
  have hrel : m⁻¹ = σ⁻¹ + s⁻¹ - 1 := by
    rw [hmdef, hσdef, inv_div, inv_div]
    field_simp
    ring
  obtain ⟨i1, m1⟩ := integrable_and_memLp_conv (measurable_nearGrad k) hF.aestronglyMeasurable
    le_rfl hs1 hs0 (by rw [inv_one]; ring) (lintegral_nearGrad_ne_top k) hFf
  obtain ⟨i2, m2⟩ := integrable_and_memLp_conv (measurable_farGrad k) hF.aestronglyMeasurable
    (one_le_two.trans hσ2.le) hs1 hm0 hrel (lintegral_farGrad_ne_top k hσ2) hFf
  rw [hsr] at m1
  have hsplit : ∀ x y, newtonGrad k (x - y) * F y
      = nearGrad k (x - y) * F y + farGrad k (x - y) * F y := fun x y => by
    rw [← add_mul, nearGrad_add_farGrad]
  refine ⟨?_, _, _, ENNReal.ofReal m, ENNReal.one_le_ofReal.2 hm1, ENNReal.ofReal_ne_top, m1, m2, ?_⟩
  · filter_upwards [i1, i2] with x h1 h2
    simp only [hsplit]
    exact h1.add h2
  · filter_upwards [i1, i2] with x h1 h2
    simp only [gradInvLap, hsplit]
    exact integral_add h1 h2

/-- `gradInvLap k F` is locally integrable for `F ∈ L^r`, `1 ≤ r < 2`. -/
theorem locallyIntegrable_gradInvLap {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r < 2) {F : Plane → ℝ}
    (hF : MemLp F r volume) (k : Fin 2) : LocallyIntegrable (gradInvLap k F) volume := by
  obtain ⟨_, G₁, G₂, m, hm1, _, h1, h2, h⟩ := exists_gradInvLap_decomp hr1 hr hF k
  exact ((h1.locallyIntegrable hr1).add (h2.locallyIntegrable hm1)).congr h.symm

/-! ### Fubini -/

/-- The absolute convergence on the product space, against a compactly supported continuous
function. -/
private lemma integrable_prod_newtonGrad {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r < 2) {F : Plane → ℝ}
    (hF : MemLp F r volume) {g : Plane → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (k : Fin 2) :
    Integrable (fun q : Plane × Plane => g q.1 * (newtonGrad k (q.1 - q.2) * F q.2))
      (volume.prod volume) := by
  have hjoint : AEStronglyMeasurable
      (fun q : Plane × Plane => g q.1 * (newtonGrad k (q.1 - q.2) * F q.2))
      (volume.prod volume) :=
    (hg.comp continuous_fst).aestronglyMeasurable.mul
      (((measurable_newtonGrad k).comp measurable_sub).aestronglyMeasurable.mul
        hF.aestronglyMeasurable.comp_snd)
  -- the absolute value of `F` in place of `F`
  have habs : MemLp (fun x => ‖F x‖) r volume := hF.norm
  have hjoint' := hjoint.eNorm
  refine ⟨hjoint, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hjoint']
  obtain ⟨_, G₁, G₂, m, hm1, _, h1, h2, h⟩ :=
    exists_gradInvLap_decomp (F := fun x => ‖F x‖) hr1 hr habs k
  -- bound by the two convolutions of the absolute values
  have hK : ∀ (z : Plane), ‖newtonGrad k z‖ₑ = ‖(fun z => ‖newtonGrad k z‖) z‖ₑ := fun z => by
    simp
  have hrt : r ≠ ⊤ := (hr.trans ENNReal.ofNat_lt_top).ne
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  set s := r.toReal with hs
  have hs1 : 1 ≤ s := by simpa using ENNReal.toReal_mono hrt hr1
  have hs2 : s < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hrt ENNReal.ofNat_ne_top).2 hr
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hsr : ENNReal.ofReal s = r := ENNReal.ofReal_toReal hrt
  have hFf : ∫⁻ x, ‖‖F x‖‖ₑ ^ s ≠ ⊤ :=
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hr0 hrt
      habs.aestronglyMeasurable).1 habs.eLpNorm_lt_top).ne
  have h2s : 0 < 2 - s := by linarith
  have h3s : 0 < 3 * s - 2 := by linarith
  set σ : ℝ := 4 * s / (3 * s - 2) with hσdef
  set n : ℝ := 4 * s / (2 - s) with hndef
  have hσ2 : 2 < σ := by
    rw [hσdef, lt_div_iff₀ h3s]; linarith
  have hn1 : 1 ≤ n := by
    rw [hndef, le_div_iff₀ h2s]; linarith
  have hn0 : 0 < n := one_pos.trans_le hn1
  have hrel : n⁻¹ = σ⁻¹ + s⁻¹ - 1 := by
    rw [hndef, hσdef, inv_div, inv_div]
    field_simp
    ring
  have key : ∀ (K : Plane → ℝ), Measurable K → ∀ (τ n : ℝ), 1 ≤ τ → 1 ≤ n →
      n⁻¹ = τ⁻¹ + s⁻¹ - 1 → ∫⁻ x, ‖K x‖ₑ ^ τ ≠ ⊤ →
      ∫⁻ x, ‖g x‖ₑ * ∫⁻ y, ‖K (x - y)‖ₑ * ‖F y‖ₑ < ⊤ := by
    intro K hK τ n hτ hn hrel hKf
    have hn0 : 0 < n := one_pos.trans_le hn
    obtain ⟨hi, hmem⟩ := integrable_and_memLp_conv (K := fun x => ‖K x‖) (F := fun x => ‖F x‖)
      hK.norm habs.aestronglyMeasurable hτ hs1 hn0 hrel (by simpa only [eNorm_norm] using hKf) hFf
    set H : Plane → ℝ := fun x => ∫ y, ‖K (x - y)‖ * ‖F y‖ with hH
    have hloc : LocallyIntegrable H volume := hmem.locallyIntegrable (ENNReal.one_le_ofReal.2 hn)
    have hgH : Integrable (fun x => g x * H x) := by
      simpa only [smul_eq_mul] using
        hloc.integrable_smul_left_of_hasCompactSupport hg hc
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (hasFiniteIntegral_iff_eNorm.1 hgH.2)
    filter_upwards [hi] with x hx
    have h0 : 0 ≤ H x := integral_nonneg fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have e1 : ∫⁻ y, ‖K (x - y)‖ₑ * ‖F y‖ₑ = ‖H x‖ₑ := by
      rw [Real.eNorm_of_nonneg h0, hH]
      rw [ofReal_integral_eq_lintegral_ofReal hx
        (Eventually.of_forall fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine lintegral_congr fun y => ?_
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    rw [e1, eNorm_mul]
  have k1 := key (nearGrad k) (measurable_nearGrad k) 1 s le_rfl hs1 (by rw [inv_one]; ring)
    (lintegral_nearGrad_ne_top k)
  have k2 := key (farGrad k) (measurable_farGrad k) σ n (one_le_two.trans hσ2.le) hn1 hrel
    (lintegral_farGrad_ne_top k hσ2)
  have hmeas : ∀ K : Plane → ℝ, Measurable K →
      AEMeasurable (fun x => ‖g x‖ₑ * ∫⁻ y, ‖K (x - y)‖ₑ * ‖F y‖ₑ) := by
    intro K hK
    have : AEMeasurable (fun q : Plane × Plane => ‖K (q.1 - q.2)‖ₑ * ‖F q.2‖ₑ)
        (volume.prod volume) :=
      (hK.comp measurable_sub).eNorm.aemeasurable.mul
        hF.aestronglyMeasurable.comp_snd.eNorm
    exact hg.eNorm.aemeasurable.mul this.lintegral_prod_right'
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
    (lt_of_eq_of_lt (lintegral_add_left' (hmeas _ (measurable_nearGrad k)) _)
      (ENNReal.add_lt_top.2 ⟨k1, k2⟩))
  have hm : ∀ K : Plane → ℝ, Measurable K →
      AEMeasurable (fun y => ‖K (x - y)‖ₑ * ‖F y‖ₑ) := fun K hK =>
    (hK.comp (measurable_id.const_sub x)).eNorm.aemeasurable.mul hF.aestronglyMeasurable.eNorm
  simp only [eNorm_mul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top, ← mul_add,
    ← lintegral_add_left' (hm _ (measurable_nearGrad k))]
  gcongr with y
  rw [← add_mul, ← nearGrad_add_farGrad k (x - y)]
  gcongr
  exact eNorm_add_le _ _

/-- A continuous compactly supported function times `gradInvLap k F`. -/
private lemma integral_mul_gradInvLap {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r < 2) {F : Plane → ℝ}
    (hF : MemLp F r volume) {g : Plane → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (k : Fin 2) : ∫ x, g x * gradInvLap k F x
      = ∫ q : Plane × Plane, g q.1 * (newtonGrad k (q.1 - q.2) * F q.2) ∂(volume.prod volume) := by
  rw [integral_prod _ (integrable_prod_newtonGrad hr1 hr hF hg hc k)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (integral_const_mul _ _).symm

/-- A continuous compactly supported function times `gradInvLap k F` is integrable. -/
theorem integrable_mul_gradInvLap {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r < 2) {F : Plane → ℝ}
    (hF : MemLp F r volume) {g : Plane → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (k : Fin 2) : Integrable fun x => g x * gradInvLap k F x := by
  simpa only [smul_eq_mul] using
    (locallyIntegrable_gradInvLap hr1 hr hF k).integrable_smul_left_of_hasCompactSupport hg hc

private lemma continuous_dir {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (v : Plane) :
    Continuous fun x => fderiv ℝ η x v :=
  (hη.continuous_fderiv (by simp)).clm_apply continuous_const

/-- `(gradInvLap 0 F, gradInvLap 1 F)` has weak divergence `F`. -/
theorem integral_fderiv_mul_gradInvLap {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r < 2) {F : Plane → ℝ}
    (hF : MemLp F r volume) {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∫ x, (fderiv ℝ η x (e 0) * gradInvLap 0 F x + fderiv ℝ η x (e 1) * gradInvLap 1 F x)
      = -∫ x, η x * F x := by
  have g0 := continuous_dir hη (e 0)
  have g1 := continuous_dir hη (e 1)
  have c0 : HasCompactSupport fun x => fderiv ℝ η x (e 0) := hc.fderiv_apply ℝ (e 0)
  have c1 : HasCompactSupport fun x => fderiv ℝ η x (e 1) := hc.fderiv_apply ℝ (e 1)
  have p0 := integrable_prod_newtonGrad hr1 hr hF g0 c0 0
  have p1 := integrable_prod_newtonGrad hr1 hr hF g1 c1 1
  rw [integral_add (integrable_mul_gradInvLap hr1 hr hF g0 c0 0)
      (integrable_mul_gradInvLap hr1 hr hF g1 c1 1),
    integral_mul_gradInvLap hr1 hr hF g0 c0, integral_mul_gradInvLap hr1 hr hF g1 c1,
    ← integral_add p0 p1, integral_prod_symm (fun q : Plane × Plane =>
      fderiv ℝ η q.1 (e 0) * (newtonGrad 0 (q.1 - q.2) * F q.2)
        + fderiv ℝ η q.1 (e 1) * (newtonGrad 1 (q.1 - q.2) * F q.2)) (p0.add p1),
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e1 : ∀ x, fderiv ℝ η x (e 0) * (newtonGrad 0 (x - y) * F y)
        + fderiv ℝ η x (e 1) * (newtonGrad 1 (x - y) * F y)
      = (fderiv ℝ η x (e 0) * newtonGrad 0 (x - y)
        + fderiv ℝ η x (e 1) * newtonGrad 1 (x - y)) * F y := fun x => by ring
  simp only [e1]
  rw [integral_mul_const, integral_fderiv_mul_newtonGrad hη hc, neg_mul]

/-- `(gradInvLap 0 F, gradInvLap 1 F)` is weakly curl free. -/
theorem integral_fderiv_mul_gradInvLap_curl {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r < 2)
    {F : Plane → ℝ} (hF : MemLp F r volume) {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) :
    ∫ x, (fderiv ℝ η x (e 0) * gradInvLap 1 F x - fderiv ℝ η x (e 1) * gradInvLap 0 F x) = 0 := by
  have g0 := continuous_dir hη (e 0)
  have g1 := continuous_dir hη (e 1)
  have c0 : HasCompactSupport fun x => fderiv ℝ η x (e 0) := hc.fderiv_apply ℝ (e 0)
  have c1 : HasCompactSupport fun x => fderiv ℝ η x (e 1) := hc.fderiv_apply ℝ (e 1)
  have p0 := integrable_prod_newtonGrad hr1 hr hF g0 c0 1
  have p1 := integrable_prod_newtonGrad hr1 hr hF g1 c1 0
  rw [integral_sub (integrable_mul_gradInvLap hr1 hr hF g0 c0 1)
      (integrable_mul_gradInvLap hr1 hr hF g1 c1 0),
    integral_mul_gradInvLap hr1 hr hF g0 c0, integral_mul_gradInvLap hr1 hr hF g1 c1,
    ← integral_sub p0 p1, integral_prod_symm (fun q : Plane × Plane =>
      fderiv ℝ η q.1 (e 0) * (newtonGrad 1 (q.1 - q.2) * F q.2)
        - fderiv ℝ η q.1 (e 1) * (newtonGrad 0 (q.1 - q.2) * F q.2)) (p0.sub p1)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  have e1 : ∀ x, fderiv ℝ η x (e 0) * (newtonGrad 1 (x - y) * F y)
        - fderiv ℝ η x (e 1) * (newtonGrad 0 (x - y) * F y)
      = (fderiv ℝ η x (e 0) * newtonGrad 1 (x - y)
        - fderiv ℝ η x (e 1) * newtonGrad 0 (x - y)) * F y := fun x => by ring
  simp only [e1, Pi.zero_apply]
  rw [integral_mul_const, integral_fderiv_mul_newtonGrad_curl hη hc, zero_mul]

end Magnetic
