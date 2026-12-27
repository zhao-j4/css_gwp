module

public import css_gwp.Tension.LowDiff.Bounds
public import css_gwp.Tension.Defs

/-!
# The lower order source at a fixed heat-time

Continuity and integrability of `-2 ε_{jk} F^{kℓ} Re(φ̄ 𝐃_ℓφ)`, and the `L^{4/3}_x` bound for the
difference of the sources of two caloric extensions.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.LowDiffAux


variable {T : ℝ} {A A' : HConn} {φ φ' : HPlane → ℂ}

/-- The lower order source of a smooth pair is continuous. -/
theorem continuousOn_lowSource (hA : ContDiffOn ℝ ∞ A (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) (j : Fin 2) :
    ContinuousOn (fun w => (lowSource A φ j w : ℂ)) (slab T) := by
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  unfold lowSource
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
    (continuousOn_finsetSum _ fun l _ => ?_))
  refine (contDiffOn_curv (isOpen_slab T) hA _ _).continuousOn.mul ?_
  exact Complex.continuous_re.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn hφ.continuousOn).mul
      (contDiffOn_covD (isOpen_slab T) hA hφ _).continuousOn)

/-- `F_{kℓ} = c F₁₂` with `|c| ≤ 1`, the same constant for every connection. -/
private lemma curv_eq_mul_magField (k l : Fin 2) : ∃ c : ℝ, |c| ≤ 1 ∧
    ∀ (B : HConn) (z : HPlane), curv B (ex k) (ex l) z = c * magField B z := by
  have h0 : ∀ (B : HConn) (i : Fin 2) (z : HPlane), curv B (ex i) (ex i) z = 0 :=
    fun B i z => by rw [curv_apply, sub_self]
  have h1 : ∀ (B : HConn) (z : HPlane), curv B (ex 1) (ex 0) z = -magField B z := fun B z => by
    rw [curv_antisymm B (ex 1) (ex 0)]
    rfl
  fin_cases k <;> fin_cases l
  · exact ⟨0, by simp, fun B z => by simp [h0]⟩
  · exact ⟨1, by simp, fun B z => by simp [magField]⟩
  · exact ⟨-1, by simp, fun B z => by simp [h1]⟩
  · exact ⟨0, by simp, fun B z => by simp [h0]⟩

private lemma abs_eps_le (j k : Fin 2) : |eps j k| ≤ 1 := by
  unfold eps
  split_ifs <;> norm_num

/-- `|F re(φ̄ D) - F' re(φ̄' D')|` is at most the sum of the three differences. -/
private lemma abs_triple_sub_le (F F' : ℝ) (p p' D D' : ℂ) :
    |F * (conj p * D).re - F' * (conj p' * D').re| ≤
      ‖(F : ℂ) - F'‖ * (‖p‖ * ‖D‖) + ‖p - p'‖ * (‖(F' : ℂ)‖ * ‖D‖) +
        ‖(F' : ℂ)‖ * (‖p'‖ * ‖D - D'‖) := by
  have hre : ∀ a b : ℂ, |(conj a * b).re| ≤ ‖a‖ * ‖b‖ := fun a b => by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, RCLike.norm_conj]
  have e : F * (conj p * D).re - F' * (conj p' * D').re =
      (F - F') * (conj p * D).re + F' * (conj (p - p') * D).re +
        F' * (conj p' * (D - D')).re := by
    simp only [map_sub, sub_mul, mul_sub, Complex.sub_re]
    ring
  rw [e, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hre _ _) (abs_nonneg _)
  · rw [abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hre _ _) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hre _ _) (abs_nonneg _)

/-- The pointwise bound for a difference of lower order sources. -/
private lemma norm_lowSource_sub_le (j : Fin 2) (z : HPlane) (h : Fin 2 → ℝ)
    (hh : ∀ l, |magField A z * (conj (φ z) * covD A (ex l) φ z).re -
      magField A' z * (conj (φ' z) * covD A' (ex l) φ' z).re| ≤ h l) :
    ‖(lowSource A φ j z : ℂ) - (lowSource A' φ' j z : ℂ)‖ ≤ 4 * ∑ l, h l := by
  have hh0 : ∀ l, 0 ≤ h l := fun l => (abs_nonneg _).trans (hh l)
  have hterm : ∀ k l, |curv A (ex k) (ex l) z * (conj (φ z) * covD A (ex l) φ z).re -
      curv A' (ex k) (ex l) z * (conj (φ' z) * covD A' (ex l) φ' z).re| ≤ h l := by
    intro k l
    obtain ⟨c, hc, hB⟩ := curv_eq_mul_magField k l
    rw [hB, hB, mul_assoc, mul_assoc, ← mul_sub, abs_mul]
    exact (mul_le_mul hc (hh l) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hk : ∀ k, |eps j k * (∑ l, curv A (ex k) (ex l) z * (conj (φ z) * covD A (ex l) φ z).re) -
      eps j k * (∑ l, curv A' (ex k) (ex l) z * (conj (φ' z) * covD A' (ex l) φ' z).re)| ≤
        ∑ l, h l := by
    intro k
    rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
    refine (mul_le_mul (abs_eps_le j k) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l _ => hterm k l)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold lowSource
  rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  have h2 := (Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun k =>
    eps j k * (∑ l, curv A (ex k) (ex l) z * (conj (φ z) * covD A (ex l) φ z).re) -
      eps j k * (∑ l, curv A' (ex k) (ex l) z * (conj (φ' z) * covD A' (ex l) φ' z).re))).trans
    (Finset.sum_le_sum fun k _ => hk k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_nsmul] at h2
  rw [abs_neg, abs_two]
  linarith only [h2]

/-- `‖N(r)‖_{L¹_x} ≤ C r^{-1/16}` for the lower order source. -/
private lemma eLpNorm_lowSource_le {r : ℝ} (hr : r ∈ Ioo 0 T) (hA : ContDiffOn ℝ ∞ A (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) {K : ℝ≥0∞} (h : LowBounds K A φ r) (j : Fin 2) :
    eLpNorm (fun x : Plane => (lowSource A φ j (r, x) : ℂ)) 1 volume ≤
      lowWt r * (16 * K ^ 3) := by
  have hF : AEStronglyMeasurable (fun x : Plane => (magField A (r, x) : ℂ)) volume :=
    HighDiffAux.aesm_slice hr (Complex.continuous_ofReal.comp_continuousOn
      (contDiffOn_curv (isOpen_slab T) hA _ _).continuousOn)
  have hp : AEStronglyMeasurable (fun x : Plane => φ (r, x)) volume :=
    HighDiffAux.aesm_slice hr hφ.continuousOn
  have hD : ∀ l, AEStronglyMeasurable (fun x : Plane => covD A (ex l) φ (r, x)) volume :=
    fun l => HighDiffAux.aesm_slice hr (contDiffOn_covD (isOpen_slab T) hA hφ _).continuousOn
  set g : Fin 2 → Plane → ℝ := fun l x =>
    ‖(magField A (r, x) : ℂ)‖ * (‖φ (r, x)‖ * ‖covD A (ex l) φ (r, x)‖) with hg
  have hgm : ∀ l, AEStronglyMeasurable (g l) volume := fun l =>
    hF.norm.mul (hp.norm.mul (hD l).norm)
  have hb : ∀ l, eLpNorm (g l) 1 volume ≤ lowWt r * K ^ 3 := by
    intro l
    have h2 : ENNReal.HolderTriple ⊤ 2 2 := ⟨by simp⟩
    have h1 : eLpNorm (fun x => ‖φ (r, x)‖ * ‖covD A (ex l) φ (r, x)‖) 2 volume ≤
        lowWt r * K * K := by
      have := eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (r := 2)
        (μ := (volume : Measure Plane)) hp.norm (hD l).norm
      rw [eLpNorm_norm _ hp, eLpNorm_norm _ (hD l)] at this
      exact this.trans (mul_le_mul' h.phi (h.d2 l))
    have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      (μ := (volume : Measure Plane)) hF.norm (hp.norm.mul (hD l).norm)
    rw [eLpNorm_norm _ hF] at this
    refine (this.trans (mul_le_mul' h.mag2 h1)).trans_eq ?_
    ring
  have hpt : ∀ x, ‖(lowSource A φ j (r, x) : ℂ)‖ ≤ 4 * ∑ l, g l x := by
    intro x
    have hz : ∀ l, |magField A (r, x) * (conj (φ (r, x)) * covD A (ex l) φ (r, x)).re -
        magField (0 : HConn) (r, x) * (conj ((0 : HPlane → ℂ) (r, x)) *
          covD (0 : HConn) (ex l) (0 : HPlane → ℂ) (r, x)).re| ≤ g l x := by
      intro l
      simp only [Pi.zero_apply, map_zero, zero_mul, Complex.zero_re, mul_zero, sub_zero, abs_mul,
        hg, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, RCLike.norm_conj]
    have h0 : lowSource (0 : HConn) (0 : HPlane → ℂ) j (r, x) = 0 := by
      simp [lowSource]
    have := norm_lowSource_sub_le (A' := 0) (φ' := 0) j (r, x) (fun l => g l x) hz
    rwa [h0, Complex.ofReal_zero, sub_zero] at this
  have hsum : eLpNorm (fun x => ∑ l, g l x) 1 volume ≤ lowWt r * (2 * K ^ 3) := by
    have e : (fun x => ∑ l, g l x) = g 0 + g 1 := by
      funext x
      simp [Fin.sum_univ_two]
    rw [e]
    refine (eLpNorm_add_le le_rfl).trans ((add_le_add (hb 0) (hb 1)).trans_eq ?_)
    ring
  have h4 : eLpNorm (fun x : Plane => (lowSource A φ j (r, x) : ℂ)) 1 volume ≤
      ENNReal.ofReal 4 * eLpNorm (fun x => ∑ l, g l x) 1 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (HighDiffAux.aesm_slice hr (continuousOn_lowSource hA hφ j))
      (Eventually.of_forall fun x => ?_) 1
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun l _ => by positivity)]
    exact hpt x
  rw [ENNReal.ofReal_ofNat] at h4
  refine h4.trans ((mul_le_mul' le_rfl hsum).trans (le_trans (le_of_eq ?_)
    (mul_le_mul' le_rfl (mul_le_mul' (show (8 : ℝ≥0∞) ≤ 16 by norm_num) le_rfl))))
  ring

/-- The lower order source is in `L¹((0, T) × ℝ²)`. -/
theorem lintegral_eLpNorm_lowSource_lt_top (hA : ContDiffOn ℝ ∞ A (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) {K : ℝ≥0} (h : ∀ r ∈ Ioo 0 T, LowBounds K A φ r)
    (hT : 0 < T) (j : Fin 2) :
    ∫⁻ r in Ioo 0 T, eLpNorm (fun x : Plane => (lowSource A φ j (r, x) : ℂ)) 1 volume < ⊤ := by
  have hC : (16 * (K : ℝ≥0∞) ^ 3) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun r hr =>
    eLpNorm_lowSource_le hr hA hφ (h r hr) j) ?_
  rw [lintegral_mul_const' _ _ hC]
  refine ENNReal.mul_lt_top ?_ hC.lt_top
  have hint : IntegrableOn (fun r : ℝ => r ^ (-(1 / 16) : ℝ)) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  exact hint.lintegral_lt_top

/-- `‖δN_j(r)‖_{L^{4/3}_x} ≤ C r^{-13/16} (d + g)` for the difference of the lower order sources,
given the bounds `LowBounds` for both extensions, `‖δF₁₂(r)‖₂ ≤ r^{-1/8} c d`,
`‖δφ(r)‖_{L² + L^∞} ≤ 4 r^{-1/16} d` and `‖δ𝐃φ(r)‖₂ ≤ r^{-1/2} g`. -/
theorem eLpNorm_lowSource_sub_le {r : ℝ} (hr : r ∈ Ioo 0 T) (hr1 : r ≤ 1)
    (hA : ContDiffOn ℝ ∞ A (slab T)) (hA' : ContDiffOn ℝ ∞ A' (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) (hφ' : ContDiffOn ℝ ∞ φ' (slab T)) {K c d g : ℝ≥0∞}
    (hK : K ≠ ⊤) (h : LowBounds K A φ r) (h' : LowBounds K A' φ' r)
    (hF : eLpNorm (fun x : Plane => (magField A (r, x) : ℂ) - (magField A' (r, x) : ℂ)) 2 volume ≤
      lowWt r ^ 2 * (c * d))
    (hN : normL2Linf (fun x : Plane => φ (r, x) - φ' (r, x)) ≤ 4 * lowWt r * d)
    (hG : ∀ l, eLpNorm (fun x : Plane => covD A (ex l) φ (r, x) - covD A' (ex l) φ' (r, x))
      2 volume ≤ lowWt r ^ 8 * g) (j : Fin 2) :
    eLpNorm (fun x : Plane => (lowSource A φ j (r, x) : ℂ) - (lowSource A' φ' j (r, x) : ℂ))
        (4 / 3) volume ≤
      8 * (c * K ^ 2 + 8 * K ^ 2 + K ^ 2) * (lowWt r ^ 13 * (d + g)) := by
  set t := lowWt r with ht
  have ht1 : 1 ≤ t := one_le_lowWt hr.1 hr1
  have ht0 : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab T) →
      AEStronglyMeasurable (fun x : Plane => (magField B (r, x) : ℂ)) volume := fun B hB =>
    HighDiffAux.aesm_slice hr (Complex.continuous_ofReal.comp_continuousOn
      (contDiffOn_curv (isOpen_slab T) hB _ _).continuousOn)
  have hp : AEStronglyMeasurable (fun x : Plane => φ (r, x)) volume :=
    HighDiffAux.aesm_slice hr hφ.continuousOn
  have hp' : AEStronglyMeasurable (fun x : Plane => φ' (r, x)) volume :=
    HighDiffAux.aesm_slice hr hφ'.continuousOn
  have hD : ∀ l, AEStronglyMeasurable (fun x : Plane => covD A (ex l) φ (r, x)) volume :=
    fun l => HighDiffAux.aesm_slice hr (contDiffOn_covD (isOpen_slab T) hA hφ _).continuousOn
  have hD' : ∀ l, AEStronglyMeasurable (fun x : Plane => covD A' (ex l) φ' (r, x)) volume :=
    fun l => HighDiffAux.aesm_slice hr (contDiffOn_covD (isOpen_slab T) hA' hφ' _).continuousOn
  set H : Fin 2 → Plane → ℝ := fun l x =>
    ‖(magField A (r, x) : ℂ) - (magField A' (r, x) : ℂ)‖ *
        (‖φ (r, x)‖ * ‖covD A (ex l) φ (r, x)‖) +
      ‖φ (r, x) - φ' (r, x)‖ *
        (‖(magField A' (r, x) : ℂ)‖ * ‖covD A (ex l) φ (r, x)‖) +
      ‖(magField A' (r, x) : ℂ)‖ *
        (‖φ' (r, x)‖ * ‖covD A (ex l) φ (r, x) - covD A' (ex l) φ' (r, x)‖) with hH
  have hHm : ∀ l, AEStronglyMeasurable (H l) volume := fun l =>
    ((((hm A hA).sub (hm A' hA')).norm.mul (hp.norm.mul (hD l).norm)).add
      ((hp.sub hp').norm.mul ((hm A' hA').norm.mul (hD l).norm))).add
      ((hm A' hA').norm.mul (hp'.norm.mul ((hD l).sub (hD' l)).norm))
  set Q := (c * K ^ 2 + 8 * K ^ 2 + K ^ 2) * (t ^ 13 * (d + g)) with hQ
  have hb : ∀ l, eLpNorm (H l) (4 / 3) volume ≤ Q := by
    intro l
    have hfin : t ^ 4 * K * (t ^ 8 * K + K) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ht0) hK)
        (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ht0) hK, hK⟩)
    refine (eLpNorm_low_term_le ((hm A hA).sub (hm A' hA')) (hm A' hA') (hp.sub hp') hp hp'
      (hD l) (hD' l) hF h.phi (h.d4 l) h'.mag4 hN (h.dTop l) (h.d2 l) h'.phi (hG l)
      hfin).trans ?_
    have e1 : t ^ 2 * (c * d) * (t * K * (t ^ 4 * K)) ≤ c * K ^ 2 * (t ^ 13 * d) := by
      have e : t ^ 2 * (c * d) * (t * K * (t ^ 4 * K)) = c * K ^ 2 * (t ^ 7 * d) := by ring
      rw [e]
      exact mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_right₀ ht1 (by norm_num)) le_rfl)
    have e2 : 4 * t * d * (t ^ 4 * K * (t ^ 8 * K + K)) ≤ 8 * K ^ 2 * (t ^ 13 * d) := by
      have h1 : t ^ 8 * K + K ≤ 2 * (t ^ 8 * K) := by
        rw [two_mul]
        exact add_le_add le_rfl (le_mul_of_one_le_left zero_le (one_le_pow₀ ht1))
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h1)).trans_eq ?_
      ring
    have e3 : t ^ 4 * K * (t * K * (t ^ 8 * g)) = K ^ 2 * (t ^ 13 * g) := by ring
    rw [e3]
    refine (add_le_add (add_le_add e1 e2) le_rfl).trans ?_
    rw [hQ, mul_add (t ^ 13), mul_add _ (t ^ 13 * d), add_mul (c * K ^ 2 + 8 * K ^ 2),
      add_mul (c * K ^ 2)]
    exact add_le_add le_self_add (mul_le_mul' le_add_self le_rfl)
  have hsum : eLpNorm (fun x => ∑ l, H l x) (4 / 3) volume ≤ 2 * Q := by
    have e : (fun x => ∑ l, H l x) = H 0 + H 1 := by
      funext x
      simp [Fin.sum_univ_two]
    have h43 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
      rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num
    rw [e, two_mul]
    exact (eLpNorm_add_le h43).trans (add_le_add (hb 0) (hb 1))
  have h4 : eLpNorm (fun x : Plane => (lowSource A φ j (r, x) : ℂ) -
      (lowSource A' φ' j (r, x) : ℂ)) (4 / 3) volume ≤
        ENNReal.ofReal 4 * eLpNorm (fun x => ∑ l, H l x) (4 / 3) volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((HighDiffAux.aesm_slice hr (continuousOn_lowSource hA hφ j)).sub
        (HighDiffAux.aesm_slice hr (continuousOn_lowSource hA' hφ' j)))
      (Eventually.of_forall fun x => ?_) _
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun l _ => by positivity)]
    exact norm_lowSource_sub_le j (r, x) (fun l => H l x) fun l => abs_triple_sub_le _ _ _ _ _ _
  rw [ENNReal.ofReal_ofNat] at h4
  refine h4.trans ((mul_le_mul' le_rfl hsum).trans_eq ?_)
  rw [hQ]
  ring

end Magnetic.LowDiffAux
