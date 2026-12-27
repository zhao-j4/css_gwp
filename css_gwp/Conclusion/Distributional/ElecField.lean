module

public import css_gwp.Conclusion.Distributional.Defs
public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.Energy
import css_gwp.Caloric.GaussTension.Basic
import css_gwp.Caloric.GeneralMetric.Approx

/-!
# The electric field of a finite-energy configuration

The electric field `F_{tj} = -ε_{jk} Im(φ̄ 𝐃^kφ) + Re(φ̄ 𝐃_jφ) + ∂_jG` of a finite-energy
configuration is in `L² + L^{6/5}`, and depends continuously on the configuration for `dist_𝔈`.

The scalar field is split into a bounded part and a part supported where `|φ| > 2`; the latter is
in `L³` because of the charge `1 - |φ|² ∈ L²`.

## Main statements

* `FEConfig.normSum_elecField_lt_top`, `tendsto_distE_elecField`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

public section

namespace Magnetic

/-- The part of `z` in the disc of radius `L`. -/
private noncomputable def lowPart (L : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ L then z else 0

/-- The part of `z` outside the disc of radius `L`. -/
private noncomputable def highPart (L : ℝ) (z : ℂ) : ℂ := z - lowPart L z

private theorem measurable_lowPart (L : ℝ) : Measurable (lowPart L) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
    measurable_const

private theorem measurable_highPart (L : ℝ) : Measurable (highPart L) :=
  measurable_id.sub (measurable_lowPart L)

private theorem norm_lowPart_le {L : ℝ} (hL : 0 ≤ L) (z : ℂ) : ‖lowPart L z‖ ≤ L := by
  unfold lowPart
  split_ifs with h
  · exact h
  · simpa using hL

private theorem eq_low_add_high (L : ℝ) (z : ℂ) : z = lowPart L z + highPart L z := by
  unfold highPart
  ring

private theorem highPart_of_le {L : ℝ} {z : ℂ} (h : ‖z‖ ≤ L) : highPart L z = 0 := by
  simp [highPart, lowPart, h]

private theorem highPart_of_lt {L : ℝ} {z : ℂ} (h : L < ‖z‖) : highPart L z = z := by
  simp [highPart, lowPart, not_le.2 h]

private theorem norm_highPart_le (L : ℝ) (z : ℂ) : ‖highPart L z‖ ≤ ‖z‖ := by
  rcases le_or_gt ‖z‖ L with h | h
  · simp [highPart_of_le h]
  · rw [highPart_of_lt h]

/-- `|z 1_{|z| > 2}|³ ≤ (1 - |z|²)²`. -/
private theorem norm_highPart_pow_three (z : ℂ) : ‖highPart 2 z‖ ^ 3 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
  rcases le_or_gt ‖z‖ 2 with h | h
  · rw [highPart_of_le h, norm_zero]
    nlinarith [sq_nonneg (1 - ‖z‖ ^ 2)]
  · rw [highPart_of_lt h]
    have h1 : 0 ≤ ‖z‖ - 2 := by linarith
    nlinarith [mul_nonneg (mul_nonneg h1 h1) h1, mul_nonneg h1 h1, pow_nonneg h1 4]

/-- `|z 1_{|z| > 2}|⁴ ≤ 2 (1 - |z|²)²`. -/
private theorem norm_highPart_pow_four (z : ℂ) :
    ‖highPart 2 z‖ ^ 4 ≤ 2 * (1 - ‖z‖ ^ 2) ^ 2 := by
  rcases le_or_gt ‖z‖ 2 with h | h
  · rw [highPart_of_le h, norm_zero]
    nlinarith [sq_nonneg (1 - ‖z‖ ^ 2)]
  · rw [highPart_of_lt h]
    have h1 : 4 ≤ ‖z‖ ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)]

private theorem eNorm_pow_le_of {u v : ℝ} (hu : 0 ≤ u) {n m : ℕ} {c : ℝ}
    (h : u ^ n ≤ c * v ^ m) (hc : 0 ≤ c) :
    (ENNReal.ofReal u) ^ n ≤ ENNReal.ofReal c * ‖v‖ₑ ^ m := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow hu, ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_left ?_ hc))
  rw [← abs_pow]
  exact le_abs_self _

private theorem lintegral_sq_eq {E : Type*} [NormedAddCommGroup E] (f : Plane → E) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 = eLpNorm f 2 volume ^ 2 ∨ ¬ AEStronglyMeasurable f volume := by
  by_cases hf : AEStronglyMeasurable f volume
  · left
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
      ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  · exact Or.inr hf

private theorem eLpNorm_three_eq {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 3 volume = (∫⁻ x, ‖f x‖ₑ ^ 3) ^ (1 / 3 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  norm_num

/-- `∫ |φ 1_{|φ| > 2}|³ ≤ ‖1 - |φ|²‖₂²`. -/
private theorem lintegral_highPart_three (X : FEConfig) :
    ∫⁻ x, ‖highPart 2 (X.φ x)‖ₑ ^ 3 ≤
      eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ^ 2 := by
  rcases lintegral_sq_eq (fun x => 1 - ‖X.φ x‖ ^ 2) with h | h
  swap
  · exact absurd X.memLp_charge.aestronglyMeasurable h
  rw [← h]
  refine lintegral_mono fun x => ?_
  have := eNorm_pow_le_of (v := 1 - ‖X.φ x‖ ^ 2) (norm_nonneg (highPart 2 (X.φ x))) (n := 3)
    (m := 2) (c := 1) (by rw [one_mul]; exact norm_highPart_pow_three _) zero_le_one
  rwa [ofReal_norm, ENNReal.ofReal_one, one_mul] at this

/-- `∫ |φ 1_{|φ| > 2}|⁴ ≤ 2 ‖1 - |φ|²‖₂²`. -/
private theorem lintegral_highPart_four (X : FEConfig) :
    ∫⁻ x, ‖highPart 2 (X.φ x)‖ₑ ^ 4 ≤
      2 * eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ^ 2 := by
  rcases lintegral_sq_eq (fun x => 1 - ‖X.φ x‖ ^ 2) with h | h
  swap
  · exact absurd X.memLp_charge.aestronglyMeasurable h
  rw [← h, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun x => ?_
  have := eNorm_pow_le_of (v := 1 - ‖X.φ x‖ ^ 2) (norm_nonneg (highPart 2 (X.φ x))) (n := 4)
    (m := 2) (c := 2) (norm_highPart_pow_four _) zero_le_two
  rwa [ofReal_norm, ENNReal.ofReal_ofNat] at this

private theorem aesm_highPart (X : FEConfig) :
    AEStronglyMeasurable (fun x => highPart 2 (X.φ x)) volume :=
  ((measurable_highPart 2).comp_aemeasurable
    X.aestronglyMeasurable_φ.aemeasurable).aestronglyMeasurable

private theorem aesm_lowPart (X : FEConfig) :
    AEStronglyMeasurable (fun x => lowPart 2 (X.φ x)) volume :=
  ((measurable_lowPart 2).comp_aemeasurable
    X.aestronglyMeasurable_φ.aemeasurable).aestronglyMeasurable

private theorem eLpNorm_highPart_three_le (X : FEConfig) :
    eLpNorm (fun x => highPart 2 (X.φ x)) 3 volume ≤
      (eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ^ 2) ^ (1 / 3 : ℝ) := by
  rw [eLpNorm_three_eq (aesm_highPart X)]
  exact ENNReal.rpow_le_rpow (lintegral_highPart_three X) (by norm_num)

private theorem holderTriple_three_two : ENNReal.HolderTriple 3 2 (6 / 5) := by
  refine ⟨?_⟩
  rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

/-- Hölder's inequality `L³ × L² → L^{6/5}` for `ā b`. -/
private theorem eLpNorm_conj_mul_le_holder {a b : Plane → ℂ} (ha : AEStronglyMeasurable a volume)
    (hb : AEStronglyMeasurable b volume) :
    eLpNorm (fun x => conj (a x) * b x) (6 / 5) volume ≤
      eLpNorm a 3 volume * eLpNorm b 2 volume := by
  have := holderTriple_three_two
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 2) (r := 6 / 5) (f := b)
    (φ := fun x => conj (a x)) (Complex.continuous_conj.comp_aestronglyMeasurable ha) hb
  have e : eLpNorm (fun x => conj (a x)) 3 volume = eLpNorm a 3 volume :=
    eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable ha) ha
      (Eventually.of_forall fun x => by simp)
  rw [e] at h
  exact h

/-- `‖ā b‖₂ ≤ C ‖b‖₂` if `|a| ≤ C`. -/
private theorem eLpNorm_conj_mul_le_bdd {a b : Plane → ℂ} (ha : AEStronglyMeasurable a volume)
    (hb : AEStronglyMeasurable b volume) {C : ℝ} (hC : ∀ᵐ x, ‖a x‖ ≤ C) :
    eLpNorm (fun x => conj (a x) * b x) 2 volume ≤ ENNReal.ofReal C * eLpNorm b 2 volume := by
  have hm : AEStronglyMeasurable (fun x => conj (a x) * b x) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable ha).mul hb
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (hC.mono fun x hx => ?_) _
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The algebraic form of the electric field: `-ε_{jk} Im h_k + Re h_j`. -/
private noncomputable def elecForm (j : Fin 2) (h : Fin 2 → Plane → ℂ) (x : Plane) : ℝ :=
  -(∑ k, eps j k * (h k x).im) + (h j x).re

private theorem eLpNorm_elecForm_le (j : Fin 2) {h : Fin 2 → Plane → ℂ}
    (hh : ∀ k, AEStronglyMeasurable (h k) volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (elecForm j h) p volume ≤
      ∑ k, eLpNorm (h k) p volume + ∑ k, eLpNorm (h k) p volume := by
  have h1 : ∀ k, AEStronglyMeasurable (fun x => eps j k * (h k x).im) volume := fun k =>
    (Complex.continuous_im.comp_aestronglyMeasurable (hh k)).const_mul _
  have e : elecForm j h = -(∑ k, fun x => eps j k * (h k x).im) + fun x => (h j x).re := by
    funext x
    simp only [elecForm, Pi.add_apply, Pi.neg_apply, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_neg]
    refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun k _ => ?_)
    refine eLpNorm_mono (h1 k) fun x => ?_
    have hε : ‖eps j k‖ ≤ 1 := by
      unfold eps
      split_ifs <;> simp
    rw [norm_mul]
    exact (mul_le_mul hε (Complex.abs_im_le_norm _) (norm_nonneg ((h k x).im)) zero_le_one).trans
      (one_mul _).le
  · refine (eLpNorm_mono (Complex.continuous_re.comp_aestronglyMeasurable (hh j))
      fun x => Complex.abs_re_le_norm _).trans ?_
    exact Finset.single_le_sum (f := fun k => eLpNorm (h k) p volume) (fun _ _ => zero_le)
      (Finset.mem_univ j)

/-- A splitting `conj-products = u + v` gives a bound for the `L² + L^{6/5}` norm. -/
private theorem normSum_elecForm_le (j : Fin 2) {u v : Fin 2 → Plane → ℂ} {d f : Plane → ℝ}
    (hu : ∀ k, AEStronglyMeasurable (u k) volume)
    (hv : ∀ k, AEStronglyMeasurable (v k) volume)
    (hf : ∀ x, f x = elecForm j (fun k y => u k y + v k y) x + d x) :
    normSum 2 (6 / 5) f ≤
      (∑ k, eLpNorm (u k) 2 volume + ∑ k, eLpNorm (u k) 2 volume) + eLpNorm d 2 volume +
        (∑ k, eLpNorm (v k) (6 / 5) volume + ∑ k, eLpNorm (v k) (6 / 5) volume) := by
  have h65 : (1 : ℝ≥0∞) ≤ 6 / 5 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  refine (iInf_le _ (fun x => elecForm j u x + d x)).trans (add_le_add ?_ ?_)
  · exact (eLpNorm_add_le one_le_two).trans
      (add_le_add (eLpNorm_elecForm_le j hu one_le_two) le_rfl)
  · have e : (fun x => f x - (elecForm j u x + d x)) = elecForm j v := by
      funext x
      rw [hf]
      simp only [elecForm, Complex.add_im, Complex.add_re, mul_add, Finset.sum_add_distrib]
      ring
    rw [e]
    exact eLpNorm_elecForm_le j hv h65

/-- The electric field `F_{tj}` of a finite-energy configuration is in `L² + L^{6/5}`. -/
theorem FEConfig.normSum_elecField_lt_top (X : FEConfig) (j : Fin 2) :
    normSum 2 (6 / 5) (X.elecField j) < ⊤ := by
  have hD : ∀ k, AEStronglyMeasurable (X.Dφ k) volume := fun k =>
    (X.memLp_Dφ k).aestronglyMeasurable
  have hu : ∀ k, AEStronglyMeasurable (fun x => conj (lowPart 2 (X.φ x)) * X.Dφ k x) volume :=
    fun k => (Complex.continuous_conj.comp_aestronglyMeasurable (aesm_lowPart X)).mul (hD k)
  have hv : ∀ k, AEStronglyMeasurable (fun x => conj (highPart 2 (X.φ x)) * X.Dφ k x) volume :=
    fun k => (Complex.continuous_conj.comp_aestronglyMeasurable (aesm_highPart X)).mul (hD k)
  refine (normSum_elecForm_le j (d := X.dG j) hu hv fun x => ?_).trans_lt ?_
  · have e : ∀ k, conj (lowPart 2 (X.φ x)) * X.Dφ k x +
        conj (highPart 2 (X.φ x)) * X.Dφ k x = conj (X.φ x) * X.Dφ k x := fun k => by
      rw [← add_mul, ← map_add, ← eq_low_add_high]
    simp only [FEConfig.elecField, FEConfig.current, elecForm, e]
  have h1 : ∀ k, eLpNorm (fun x => conj (lowPart 2 (X.φ x)) * X.Dφ k x) 2 volume < ⊤ :=
    fun k => (eLpNorm_conj_mul_le_bdd (aesm_lowPart X) (hD k)
      (Eventually.of_forall fun x => norm_lowPart_le zero_le_two _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (X.memLp_Dφ k).eLpNorm_lt_top)
  have h2 : ∀ k, eLpNorm (fun x => conj (highPart 2 (X.φ x)) * X.Dφ k x) (6 / 5) volume < ⊤ :=
    fun k => (eLpNorm_conj_mul_le_holder (aesm_highPart X) (hD k)).trans_lt
      (ENNReal.mul_lt_top ((eLpNorm_highPart_three_le X).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
          (ENNReal.pow_ne_top X.memLp_charge.eLpNorm_ne_top)))
        (X.memLp_Dφ k).eLpNorm_lt_top)
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩,
    (X.memLp_dG j).eLpNorm_lt_top⟩, ENNReal.add_lt_top.2 ⟨?_, ?_⟩⟩
  all_goals refine ENNReal.sum_lt_top.2 fun k _ => ?_
  exacts [h1 k, h1 k, h2 k, h2 k]

/-! ### Continuity -/

variable {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig}

private theorem tendsto_zero_of_le' {u v : ι → ℝ≥0∞} (hv : Tendsto v l (𝓝 0))
    (h : ∀ i, u i ≤ v i) : Tendsto u l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv (fun _ => zero_le) h

/-- The part of `φ_i - φ` which is larger than `η`. -/
private noncomputable def bigPart (η : ℝ) (X Y : FEConfig) (x : Plane) : ℂ :=
  highPart η (X.φ x - Y.φ x)

private theorem aesm_bigPart (η : ℝ) (X Y : FEConfig) :
    AEStronglyMeasurable (bigPart η X Y) volume :=
  ((measurable_highPart η).comp_aemeasurable (X.aestronglyMeasurable_φ.sub
    Y.aestronglyMeasurable_φ).aemeasurable).aestronglyMeasurable

/-- Where `|f| > η`, smallness in `L² + L^∞` controls the `L²` norm. -/
private theorem eLpNorm_highPart_two_le {η : ℝ} {f : Plane → ℂ}
    (hf : AEStronglyMeasurable f volume) (h : normL2Linf f < ENNReal.ofReal (η / 2)) :
    eLpNorm (fun x => highPart η (f x)) 2 volume ≤ 2 * normL2Linf f := by
  have hF : AEStronglyMeasurable (fun x => highPart η (f x)) volume :=
    ((measurable_highPart η).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  have key : ∀ g : Plane → ℂ, eLpNorm g 2 volume + eLpNorm (fun x => f x - g x) ⊤ volume <
      ENNReal.ofReal (η / 2) → eLpNorm (fun x => highPart η (f x)) 2 volume ≤
        2 * (eLpNorm g 2 volume + eLpNorm (fun x => f x - g x) ⊤ volume) := by
    intro g hg
    have hinf : eLpNorm (fun x => f x - g x) ⊤ volume < ENNReal.ofReal (η / 2) :=
      le_add_self.trans_lt hg
    have hgm : AEStronglyMeasurable g volume := by
      by_contra hc
      rw [eLpNorm_of_not_aestronglyMeasurable hc] at hg
      simp at hg
    have hae : ∀ᵐ x, ‖highPart η (f x)‖ ≤ 2 * ‖g x‖ := by
      have hsub : AEStronglyMeasurable (fun x => f x - g x) volume := hf.sub hgm
      rw [eLpNorm_exponent_top hsub] at hinf
      filter_upwards [ae_le_eLpNormEssSup (f := fun x => f x - g x) (μ := volume)] with x hx
      have h1 : ‖f x - g x‖ < η / 2 := by
        have := hx.trans_lt hinf
        rw [← ofReal_norm] at this
        exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1
      rcases le_or_gt ‖f x‖ η with h2 | h2
      · rw [highPart_of_le h2, norm_zero]
        positivity
      · rw [highPart_of_lt h2]
        have := norm_le_norm_add_norm_sub' (f x) (g x)
        linarith
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF hae 2).trans ?_
    rw [ENNReal.ofReal_ofNat]
    exact mul_le_mul_right le_self_add _
  have h2 : normL2Linf f = ⨅ g : {g : Plane → ℂ // eLpNorm g 2 volume +
      eLpNorm (fun x => f x - g x) ⊤ volume < ENNReal.ofReal (η / 2)},
      eLpNorm g.1 2 volume + eLpNorm (fun x => f x - g.1 x) ⊤ volume := by
    refine le_antisymm (le_iInf fun g => iInf_le _ g.1) ?_
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨g, hg⟩ := iInf_lt_iff.1 (lt_min hc h)
    exact (iInf_le _ ⟨g, hg.trans_le (min_le_right _ _)⟩).trans
      (hg.le.trans (min_le_left _ _))
  rw [h2, ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  exact le_iInf fun g => key g.1 g.2

/-- Pointwise bound for the cube of the big part of a difference. -/
private theorem norm_highPart_sub_pow {η L : ℝ} (hL : 8 ≤ L) (a b : ℂ) :
    ‖highPart η (a - b)‖ ^ 3 ≤ L * ‖highPart η (a - b)‖ ^ 2 +
      128 / L * (‖highPart 2 a‖ ^ 4 + ‖highPart 2 b‖ ^ 4) := by
  set w := ‖highPart η (a - b)‖ with hw
  have hw0 : 0 ≤ w := norm_nonneg _
  have hL0 : 0 < L := by linarith
  have h4 : 0 ≤ 128 / L * (‖highPart 2 a‖ ^ 4 + ‖highPart 2 b‖ ^ 4) := by positivity
  rcases le_or_gt w L with h | h
  · have : w ^ 3 ≤ L * w ^ 2 := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right h (by positivity)
    linarith
  have hlow : ∀ z : ℂ, ‖z‖ ≤ ‖highPart 2 z‖ + 2 := by
    intro z
    rcases le_or_gt ‖z‖ 2 with hz | hz
    · exact hz.trans (le_add_of_nonneg_left (norm_nonneg _))
    · rw [highPart_of_lt hz]
      linarith
  set p := ‖highPart 2 a‖
  set q := ‖highPart 2 b‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hwpq : w ≤ 2 * (p + q) := by
    have h1 : w ≤ ‖a - b‖ := norm_highPart_le _ _
    have h2 := (norm_sub_le a b).trans (add_le_add (hlow a) (hlow b))
    linarith
  have h5 : w ^ 4 ≤ 128 * (p ^ 4 + q ^ 4) := by
    have h6 : (p + q) ^ 4 ≤ 8 * (p ^ 4 + q ^ 4) := by
      have h7 : (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by nlinarith [sq_nonneg (p - q)]
      calc (p + q) ^ 4 = ((p + q) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (p ^ 2 + q ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h7 2
        _ ≤ 8 * (p ^ 4 + q ^ 4) := by nlinarith [sq_nonneg (p ^ 2 - q ^ 2)]
    calc w ^ 4 ≤ (2 * (p + q)) ^ 4 := pow_le_pow_left₀ hw0 hwpq 4
      _ = 16 * (p + q) ^ 4 := by ring
      _ ≤ 128 * (p ^ 4 + q ^ 4) := by linarith
  have h8 : w ^ 3 ≤ 128 / L * (p ^ 4 + q ^ 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
    refine le_trans ?_ h5
    rw [show w ^ 4 = w ^ 3 * w from pow_succ w 3]
    exact mul_le_mul_of_nonneg_left h.le (pow_nonneg hw0 3)
  exact h8.trans (le_add_of_nonneg_left (by positivity))

private theorem lintegral_bigPart_three_le {η L : ℝ} (hL : 8 ≤ L) (X Y : FEConfig) :
    ∫⁻ x, ‖bigPart η X Y x‖ₑ ^ 3 ≤
      ENNReal.ofReal L * eLpNorm (bigPart η X Y) 2 volume ^ 2 +
      ENNReal.ofReal (128 / L) * (2 * eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ^ 2 +
        2 * eLpNorm (fun x => 1 - ‖Y.φ x‖ ^ 2) 2 volume ^ 2) := by
  have hL0 : 0 < L := by linarith
  have h2 : ∫⁻ x, ‖bigPart η X Y x‖ₑ ^ 2 = eLpNorm (bigPart η X Y) 2 volume ^ 2 :=
    (lintegral_sq_eq _).resolve_right (not_not.2 (aesm_bigPart η X Y))
  have hpt : ∀ x, ‖bigPart η X Y x‖ₑ ^ 3 ≤ ENNReal.ofReal L * ‖bigPart η X Y x‖ₑ ^ 2 +
      ENNReal.ofReal (128 / L) *
        (‖highPart 2 (X.φ x)‖ₑ ^ 4 + ‖highPart 2 (Y.φ x)‖ₑ ^ 4) := by
    intro x
    have h := ENNReal.ofReal_le_ofReal (norm_highPart_sub_pow (η := η) hL (X.φ x) (Y.φ x))
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hL0.le,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)] at h
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, bigPart] using h
  have hm : ∀ Z : FEConfig, AEMeasurable (fun x => ‖highPart 2 (Z.φ x)‖ₑ ^ 4) volume :=
    fun Z => (aesm_highPart Z).eNorm.pow_const 4
  refine (lintegral_mono hpt).trans ?_
  have hm2 : AEMeasurable (fun x => ENNReal.ofReal (128 / L) *
      (‖highPart 2 (X.φ x)‖ₑ ^ 4 + ‖highPart 2 (Y.φ x)‖ₑ ^ 4)) volume :=
    (show AEMeasurable (fun x => ‖highPart 2 (X.φ x)‖ₑ ^ 4 + ‖highPart 2 (Y.φ x)‖ₑ ^ 4) volume
      from (hm X).add (hm Y)).const_mul _
  rw [lintegral_add_right' _ hm2,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (hm X), h2]
  exact add_le_add le_rfl (mul_le_mul_right
    (add_le_add (lintegral_highPart_four X) (lintegral_highPart_four Y)) _)

/-- The charge `1 - |φ|²` stays bounded in `L²` along a convergent family. -/
private theorem eventually_charge_le (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ eLpNorm (fun x => 1 - ‖Y.φ x‖ ^ 2) 2 volume ≤ M ∧
      ∀ᶠ i in l, eLpNorm (fun x => 1 - ‖(X i).φ x‖ ^ 2) 2 volume ≤ M := by
  set c := eLpNorm (fun x => 1 - ‖Y.φ x‖ ^ 2) 2 volume with hc
  have hct : c ≠ ⊤ := Y.memLp_charge.eLpNorm_ne_top
  refine ⟨c + 2 * (1 + 2), ENNReal.add_ne_top.2 ⟨hct, by finiteness⟩, le_self_add, ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h 1 one_pos] with i hi
  have hG : eLpNorm (fun x => (X i).G x - Y.G x) 2 volume ≤ 1 :=
    le_trans (le_self_add.trans ((le_add_self.trans le_self_add).trans le_self_add)) hi
  have hda : ∀ j k, eLpNorm (fun x => (X i).da j k x - Y.da j k x) 2 volume ≤ 1 := by
    intro j k
    refine le_trans ?_ hi
    refine (Finset.single_le_sum
      (f := fun k => eLpNorm (fun x => (X i).da j k x - Y.da j k x) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans ?_
    refine (Finset.single_le_sum
      (f := fun j => ∑ k, eLpNorm (fun x => (X i).da j k x - Y.da j k x) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans ?_
    exact (le_add_self.trans le_add_self).trans le_self_add
  have hF : eLpNorm (fun x => (X i).F x - Y.F x) 2 volume ≤ 2 := by
    have e : (fun x => (X i).F x - Y.F x) = (fun x => (X i).da 0 1 x - Y.da 0 1 x) -
        fun x => (X i).da 1 0 x - Y.da 1 0 x := by
      funext x
      simp only [FEConfig.F, Pi.sub_apply]
      ring
    rw [e]
    exact (eLpNorm_sub_le one_le_two).trans
      ((add_le_add (hda 0 1) (hda 1 0)).trans_eq one_add_one_eq_two)
  have e : (fun x => 1 - ‖(X i).φ x‖ ^ 2) = (fun x => 1 - ‖Y.φ x‖ ^ 2) + (2 : ℝ) •
      ((fun x => (X i).G x - Y.G x) + fun x => (X i).F x - Y.F x) := by
    funext x
    simp only [FEConfig.G, gaussTension, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
  rw [eLpNorm_const_smul, show ‖(2 : ℝ)‖ₑ = 2 by
    rw [Real.eNorm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]]
  exact mul_le_mul_right ((eLpNorm_add_le one_le_two).trans (add_le_add hG hF)) _

/-- The part of `φ_i - φ` larger than `η` tends to zero in `L³`. -/
private theorem tendsto_eLpNorm_bigPart {η : ℝ} (hη : 0 < η)
    (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (bigPart η (X i) Y) 3 volume) l (𝓝 0) := by
  have h0 : Tendsto (fun i => normL2Linf (fun x => (X i).φ x - Y.φ x)) l (𝓝 0) :=
    tendsto_zero_of_le' h fun _ => le_add_self
  have h2 : Tendsto (fun i => eLpNorm (bigPart η (X i) Y) 2 volume) l (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := 2) h0 (Or.inr ENNReal.ofNat_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [h0.eventually_lt_const (u := ENNReal.ofReal (η / 2))
      (ENNReal.ofReal_pos.2 (by positivity))] with i hi
    exact eLpNorm_highPart_two_le
      ((X i).aestronglyMeasurable_φ.sub Y.aestronglyMeasurable_φ) hi
  obtain ⟨M, hM, hY, hX⟩ := eventually_charge_le h
  set B : ℝ≥0∞ := 2 * M ^ 2 + 2 * M ^ 2 with hB
  have hBt : B ≠ ⊤ := by
    have := ENNReal.pow_ne_top (n := 2) hM
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top this,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top this⟩
  have h3 : Tendsto (fun i => ∫⁻ x, ‖bigPart η (X i) Y x‖ₑ ^ 3) l (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    have hsmall : Tendsto (fun L : ℝ => ENNReal.ofReal (128 / L) * B) atTop (𝓝 0) := by
      have h1 := ENNReal.tendsto_ofReal
        (Tendsto.const_div_atTop (tendsto_id (α := ℝ)) (128 : ℝ))
      rw [ENNReal.ofReal_zero] at h1
      have h4 := ENNReal.Tendsto.mul_const (b := B) h1 (Or.inr hBt)
      rwa [zero_mul] at h4
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨L, hL1, hL8⟩ :=
      ((ENNReal.tendsto_nhds_zero.1 hsmall (ε / 2) hε2).and (eventually_ge_atTop 8)).exists
    have h5 : Tendsto (fun i => ENNReal.ofReal L * eLpNorm (bigPart η (X i) Y) 2 volume ^ 2) l
        (𝓝 0) := by
      have h6 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L)
        (ENNReal.Tendsto.pow (n := 2) h2) (Or.inr ENNReal.ofReal_ne_top)
      rwa [zero_pow two_ne_zero, mul_zero] at h6
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h5 (ε / 2) hε2, hX] with i hi hXi
    refine (lintegral_bigPart_three_le hL8 (X i) Y).trans ?_
    rw [← ENNReal.add_halves ε]
    refine add_le_add hi (le_trans (mul_le_mul_right ?_ _) hL1)
    exact add_le_add (mul_le_mul_right (pow_le_pow_left' hXi 2) _)
      (mul_le_mul_right (pow_le_pow_left' hY 2) _)
  have h4 := h3.ennrpow_const (1 / 3 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
  exact h4.congr fun i => (eLpNorm_three_eq (aesm_bigPart η (X i) Y)).symm

/-- The electric field `F_{tj}` depends continuously on the configuration, from `dist_𝔈` to
`L² + L^{6/5}`. -/
theorem tendsto_distE_elecField {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig}
    (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) (j : Fin 2) :
    Tendsto (fun i => normSum 2 (6 / 5) (fun x => (X i).elecField j x - Y.elecField j x)) l
      (𝓝 0) := by
  set D : ℝ≥0∞ := ∑ k, eLpNorm (Y.Dφ k) 2 volume with hD
  have hDt : D ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ => (Y.memLp_Dφ k).eLpNorm_ne_top
  obtain ⟨M, hM, -, hX⟩ := eventually_charge_le h
  set P : ℝ≥0∞ := (M ^ 2) ^ (1 / 3 : ℝ) with hP
  have hPt : P ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.pow_ne_top hM)
  have hδD : ∀ k, Tendsto (fun i => eLpNorm (fun x => (X i).Dφ k x - Y.Dφ k x) 2 volume) l
      (𝓝 0) := fun k => tendsto_zero_of_le' h fun i =>
    (Finset.single_le_sum
      (f := fun k => eLpNorm (fun x => (X i).Dφ k x - Y.Dφ k x) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      (le_self_add.trans (le_self_add.trans le_self_add))
  have hδG : Tendsto (fun i => eLpNorm (fun x => (X i).dG j x - Y.dG j x) 2 volume) l (𝓝 0) :=
    tendsto_zero_of_le' h fun i =>
      (Finset.single_le_sum
        (f := fun j => eLpNorm (fun x => (X i).dG j x - Y.dG j x) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (le_add_self.trans ((le_add_self.trans le_self_add).trans le_self_add))
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  -- choose the threshold `η`
  have hsmall : Tendsto (fun η : ℝ => (∑ _k : Fin 2, ENNReal.ofReal η * D) +
      ∑ _k : Fin 2, ENNReal.ofReal η * D) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal η * D) (𝓝[>] 0) (𝓝 0) := by
      have h2 := ENNReal.Tendsto.mul_const (b := D)
        (ENNReal.tendsto_ofReal (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
          (a := 0)))) (Or.inr hDt)
      rwa [ENNReal.ofReal_zero, zero_mul] at h2
    have h3 := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun _ _ => h1
    rw [Finset.sum_const_zero] at h3
    have h4 := h3.add h3
    rwa [add_zero] at h4
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨η, hη1, hη⟩ := ((ENNReal.tendsto_nhds_zero.1 hsmall (ε / 2) hε2).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  -- the remaining terms tend to zero
  have hw := tendsto_eLpNorm_bigPart (η := η) hη h
  set R : ι → ℝ≥0∞ := fun i =>
    ((∑ k, (2 : ℝ≥0∞) * eLpNorm (fun x => (X i).Dφ k x - Y.Dφ k x) 2 volume) +
      ∑ k, (2 : ℝ≥0∞) * eLpNorm (fun x => (X i).Dφ k x - Y.Dφ k x) 2 volume) +
    eLpNorm (fun x => (X i).dG j x - Y.dG j x) 2 volume +
    ((∑ k, (P * eLpNorm (fun x => (X i).Dφ k x - Y.Dφ k x) 2 volume +
        eLpNorm (bigPart η (X i) Y) 3 volume * D)) +
      ∑ k, (P * eLpNorm (fun x => (X i).Dφ k x - Y.Dφ k x) 2 volume +
        eLpNorm (bigPart η (X i) Y) 3 volume * D)) with hR
  have hRlim : Tendsto R l (𝓝 0) := by
    have h1 : Tendsto (fun i => ∑ k, (2 : ℝ≥0∞) *
        eLpNorm (fun x => (X i).Dφ k x - Y.Dφ k x) 2 volume) l (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun k _ =>
        ENNReal.Tendsto.const_mul (a := 2) (hδD k) (Or.inr ENNReal.ofNat_ne_top)
      simpa using this
    have h2 : Tendsto (fun i => ∑ k, (P * eLpNorm (fun x => (X i).Dφ k x - Y.Dφ k x) 2 volume +
        eLpNorm (bigPart η (X i) Y) 3 volume * D)) l (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun k _ =>
        (ENNReal.Tendsto.const_mul (a := P) (hδD k) (Or.inr hPt)).add
          (ENNReal.Tendsto.mul_const (b := D) hw (Or.inr hDt))
      simpa using this
    have := ((h1.add h1).add hδG).add (h2.add h2)
    simpa only [add_zero] using this
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hRlim (ε / 2) hε2, hX] with i hi hXi
  set δD : Fin 2 → Plane → ℂ := fun k x => (X i).Dφ k x - Y.Dφ k x with hδDdef
  set δφ : Plane → ℂ := fun x => (X i).φ x - Y.φ x with hδφdef
  set w : Plane → ℂ := bigPart η (X i) Y with hwdef
  set s : Plane → ℂ := fun x => lowPart η (δφ x) with hsdef
  have hsm : AEStronglyMeasurable s volume :=
    ((measurable_lowPart η).comp_aemeasurable ((X i).aestronglyMeasurable_φ.sub
      Y.aestronglyMeasurable_φ).aemeasurable).aestronglyMeasurable
  have hwm : AEStronglyMeasurable w volume := aesm_bigPart η (X i) Y
  have hDm : ∀ k, AEStronglyMeasurable (δD k) volume := fun k =>
    ((X i).memLp_Dφ k).aestronglyMeasurable.sub (Y.memLp_Dφ k).aestronglyMeasurable
  have hYm : ∀ k, AEStronglyMeasurable (Y.Dφ k) volume := fun k =>
    (Y.memLp_Dφ k).aestronglyMeasurable
  have hDY : ∀ k, eLpNorm (Y.Dφ k) 2 volume ≤ D := fun k =>
    Finset.single_le_sum (f := fun k => eLpNorm (Y.Dφ k) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_univ k)
  have m1 : ∀ (a b : Plane → ℂ), AEStronglyMeasurable a volume → AEStronglyMeasurable b volume →
      AEStronglyMeasurable (fun x => conj (a x) * b x) volume := fun a b ha hb =>
    (Complex.continuous_conj.comp_aestronglyMeasurable ha).mul hb
  have hu : ∀ k, AEStronglyMeasurable (fun x =>
      conj (lowPart 2 ((X i).φ x)) * δD k x + conj (s x) * Y.Dφ k x) volume := fun k =>
    (m1 _ _ (aesm_lowPart (X i)) (hDm k)).add (m1 _ _ hsm (hYm k))
  have hv : ∀ k, AEStronglyMeasurable (fun x =>
      conj (highPart 2 ((X i).φ x)) * δD k x + conj (w x) * Y.Dφ k x) volume := fun k =>
    (m1 _ _ (aesm_highPart (X i)) (hDm k)).add (m1 _ _ hwm (hYm k))
  refine (normSum_elecForm_le j (d := fun x => (X i).dG j x - Y.dG j x) hu hv
    fun x => ?_).trans ?_
  · have e : ∀ k, (conj (lowPart 2 ((X i).φ x)) * δD k x + conj (s x) * Y.Dφ k x) +
        (conj (highPart 2 ((X i).φ x)) * δD k x + conj (w x) * Y.Dφ k x) =
        conj ((X i).φ x) * (X i).Dφ k x - conj (Y.φ x) * Y.Dφ k x := by
      intro k
      have h1 : lowPart 2 ((X i).φ x) + highPart 2 ((X i).φ x) = (X i).φ x :=
        (eq_low_add_high _ _).symm
      have h2 : s x + w x = (X i).φ x - Y.φ x := (eq_low_add_high _ _).symm
      have h3 := congrArg conj h1
      have h4 := congrArg conj h2
      rw [map_add] at h3
      rw [map_add, map_sub] at h4
      simp only [hδDdef]
      linear_combination ((X i).Dφ k x - Y.Dφ k x) * h3 + Y.Dφ k x * h4
    simp only [FEConfig.elecField, FEConfig.current, elecForm, e, Complex.sub_im, Complex.sub_re,
      mul_sub, Finset.sum_sub_distrib]
    ring
  have hU : ∀ k, eLpNorm (fun x => conj (lowPart 2 ((X i).φ x)) * δD k x +
      conj (s x) * Y.Dφ k x) 2 volume ≤
      2 * eLpNorm (δD k) 2 volume + ENNReal.ofReal η * D := by
    intro k
    refine (eLpNorm_add_le (f := fun x => conj (lowPart 2 ((X i).φ x)) * δD k x)
      (g := fun x => conj (s x) * Y.Dφ k x) one_le_two).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_conj_mul_le_bdd (aesm_lowPart (X i)) (hDm k) (C := 2)
        (Eventually.of_forall fun x => norm_lowPart_le zero_le_two _)).trans_eq ?_
      rw [ENNReal.ofReal_ofNat]
    · exact (eLpNorm_conj_mul_le_bdd hsm (hYm k)
        (Eventually.of_forall fun x => norm_lowPart_le (le_of_lt hη) _)).trans
        (mul_le_mul_right (hDY k) _)
  have hV : ∀ k, eLpNorm (fun x => conj (highPart 2 ((X i).φ x)) * δD k x +
      conj (w x) * Y.Dφ k x) (6 / 5) volume ≤
      P * eLpNorm (δD k) 2 volume + eLpNorm w 3 volume * D := by
    intro k
    have h65 : (1 : ℝ≥0∞) ≤ 6 / 5 := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    refine (eLpNorm_add_le (f := fun x => conj (highPart 2 ((X i).φ x)) * δD k x)
      (g := fun x => conj (w x) * Y.Dφ k x) h65).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_conj_mul_le_holder (aesm_highPart (X i)) (hDm k)).trans
        (mul_le_mul_left ?_ _)
      exact (eLpNorm_highPart_three_le (X i)).trans
        (ENNReal.rpow_le_rpow (pow_le_pow_left' hXi 2) (by norm_num))
    · exact (eLpNorm_conj_mul_le_holder hwm (hYm k)).trans (mul_le_mul_right (hDY k) _)
  have hsum := add_le_add (add_le_add (add_le_add
    (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hU k)
    (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hU k))
    (le_refl (eLpNorm (fun x => (X i).dG j x - Y.dG j x) 2 volume)))
    (add_le_add (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hV k)
      (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hV k))
  refine hsum.trans ?_
  rw [← ENNReal.add_halves ε]
  refine le_trans (le_of_eq ?_) (add_le_add hi hη1)
  simp only [hR, hwdef, hδDdef, Fin.sum_univ_two]
  ring

end Magnetic
