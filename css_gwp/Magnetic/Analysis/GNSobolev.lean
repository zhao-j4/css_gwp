module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.MeanInequalities
import css_gwp.Magnetic.Analysis.Ladyzhenskaya

/-!
# Gagliardo–Nirenberg inequality on `ℝ²`

For `2 ≤ p < ∞` and `C¹` compactly supported `u : ℝ² → ℂ`,
`‖u‖_{L^p} ≤ C_p ‖u‖_{L²}^{2/p} ‖Du‖_{L²}^{1-2/p}`.
-/

public section

open MeasureTheory ENNReal NNReal

namespace Magnetic

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- `∫ ‖u‖^r`. -/
private noncomputable def Ir (u : E2 → ℂ) (r : ℝ) : ℝ≥0∞ := ∫⁻ x, ‖u x‖ₑ ^ r
/-- `∫ ‖Du‖²`. -/
private noncomputable def Dd (u : E2 → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ)

private lemma Ir_lt_top {u : E2 → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    {r : ℝ} (hr : 0 < r) : Ir u r < ∞ := by
  have h := hu.continuous.memLp_of_hasCompactSupport (μ := (volume : Measure E2)) (p := ENNReal.ofReal r) hc
  have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hr)
    ENNReal.ofReal_ne_top h.eLpNorm_lt_top
  rwa [ENNReal.toReal_ofReal hr.le] at this

private lemma Dd_lt_top {u : E2 → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Dd u < ∞ := by
  have hc' : HasCompactSupport (fderiv ℝ u) := hc.fderiv ℝ
  have h := (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
    (μ := (volume : Measure E2)) (p := 2) hc'
  have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simp) (by simp) h.eLpNorm_lt_top
  simpa [Dd] using this

/-- Interpolation for `∫ ‖u‖^r`. -/
private lemma Ir_interp {u : E2 → ℂ} (hu : Continuous u) {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Ir u (a * l + b * (1 - l)) ≤ Ir u a ^ l * Ir u b ^ (1 - l) := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := (volume : Measure E2))
    (f := fun x => ‖u x‖ₑ ^ a) (g := fun x => ‖u x‖ₑ ^ b)
    (by fun_prop) (by fun_prop) hl0 (sub_nonneg.2 hl1) (by ring)
  unfold Ir
  convert h using 2
  funext x
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ENNReal.rpow_add_of_nonneg _ _ (by positivity) (mul_nonneg hb (sub_nonneg.2 hl1))]

/-- The `L¹`-Sobolev step applied to `‖u‖^{p/2}`. -/
private lemma step1 {p : ℝ} (hp : 4 ≤ p) {u : E2 → ℂ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) :
    Ir u p ^ (1 / 2 : ℝ) ≤ (eLpNormLESNormFDerivOneConst (volume : Measure E2) 2 : ℝ≥0∞) *
      ENNReal.ofReal (p / 2) * (Ir u (p - 2) ^ (1 / 2 : ℝ) * Dd u ^ (1 / 2 : ℝ)) := by
  have hfr : Module.finrank ℝ E2 = 2 := by simp
  have hn : NNReal.HolderConjugate (Module.finrank ℝ E2) (2 : ℝ≥0) := by
    rw [hfr]; exact_mod_cast (NNReal.HolderConjugate.two_two)
  set γ : ℝ≥0 := (p / 2).toNNReal with hγdef
  have hγ : (γ : ℝ) = p / 2 := Real.coe_toNNReal _ (by linarith)
  have h1γ : 1 < (γ : ℝ) := by rw [hγ]; linarith
  have h1γ' : 1 < γ := by exact_mod_cast h1γ
  set v : E2 → ℝ := fun x ↦ ‖u x‖ ^ (γ : ℝ) with hv
  have hvc : ContDiff ℝ 1 v := hu.norm_rpow h1γ
  have hvs : HasCompactSupport v := hc.norm.rpow_const (by positivity)
  set C := eLpNormLESNormFDerivOneConst (volume : Measure E2) 2
  have h2 : (2 : ℝ) * (γ : ℝ) = p := by rw [hγ]; ring
  have hG := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure E2) hvc hvs hn
  have h7 := hu.continuous
  have h8 := hu.continuous_fderiv one_ne_zero
  have hmeas : AEMeasurable (fun x => ‖u x‖ₑ ^ ((γ : ℝ) - 1)) volume := by fun_prop
  have hmeas' : AEMeasurable (fun x => ‖fderiv ℝ u x‖ₑ) volume := by fun_prop
  calc Ir u p ^ (1 / 2 : ℝ) = eLpNorm v (2 : ℝ≥0) volume := by
        rw [eLpNorm_nnreal_eq_lintegral (by norm_num) hvc.continuous.aestronglyMeasurable]
        simp only [Ir, v]
        simp (discharger := positivity) [Real.eNorm_rpow_of_nonneg]
        congr 1
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1; push_cast; linarith
    _ ≤ C * eLpNorm (fderiv ℝ v) 1 volume := by simpa using hG
    _ = C * ∫⁻ x, ‖fderiv ℝ v x‖ₑ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hvc.continuous_fderiv one_ne_zero).aestronglyMeasurable]
    _ ≤ C * γ * ∫⁻ x, ‖u x‖ₑ ^ ((γ : ℝ) - 1) * ‖fderiv ℝ u x‖ₑ := by
      rw [mul_assoc, ← lintegral_const_mul γ]
      · gcongr
        simp_rw [← mul_assoc]
        exact eNorm_fderiv_norm_rpow_le (hu.differentiable one_ne_zero) h1γ'
      · fun_prop
    _ ≤ C * γ * ((∫⁻ x, (‖u x‖ₑ ^ ((γ : ℝ) - 1)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
      gcongr
      have := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E2)
        (Real.HolderConjugate.two_two) hmeas (g := fun x => ‖fderiv ℝ u x‖ₑ) hmeas'
      simpa using this
    _ = _ := by
      have : ∀ x : E2, (‖u x‖ₑ ^ ((γ : ℝ) - 1)) ^ (2 : ℝ) = ‖u x‖ₑ ^ (p - 2) := fun x => by
        rw [← ENNReal.rpow_mul]; congr 1; rw [hγ]; ring
      simp only [this, Ir, Dd]
      have : ((γ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (p / 2) := by
        rw [← hγ]; exact (ENNReal.ofReal_coe_nnreal).symm
      rw [this]

private lemma alg_core {a n d k l q : ℝ} (ha : 0 ≤ a) (hn : 0 < n) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hq : 0 < q) (hlq : l * q = 2)
    (h : n ^ (1 / 2 : ℝ) ≤ k * ((a ^ l * n ^ (1 - l)) ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ))) :
    n ≤ k ^ q * a * d ^ (q / 2) := by
  have hl : 0 < l := by
    by_contra hh; rw [not_lt] at hh; nlinarith
  have hX : 0 < n ^ ((1 - l) / 2) := Real.rpow_pos_of_pos hn _
  have e1 : n ^ (1 / 2 : ℝ) = n ^ (l / 2) * n ^ ((1 - l) / 2) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  have e2 : (a ^ l * n ^ (1 - l)) ^ (1 / 2 : ℝ) = a ^ (l / 2) * n ^ ((1 - l) / 2) := by
    rw [Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hn.le _), ← Real.rpow_mul ha,
      ← Real.rpow_mul hn.le]
    congr 2 <;> ring
  rw [e1, e2] at h
  have h1 : n ^ (l / 2) ≤ k * (a ^ (l / 2) * d ^ (1 / 2 : ℝ)) := by
    have : n ^ (l / 2) * n ^ ((1 - l) / 2) ≤ (k * (a ^ (l / 2) * d ^ (1 / 2 : ℝ))) * n ^ ((1 - l) / 2) := by
      calc _ ≤ _ := h
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hX
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hn.le _) h1 hq.le
  rw [← Real.rpow_mul hn.le, Real.mul_rpow hk (by positivity),
    Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hd _),
    ← Real.rpow_mul ha, ← Real.rpow_mul hd] at h2
  have e3 : l / 2 * q = 1 := by linarith
  rw [e3, Real.rpow_one, Real.rpow_one] at h2
  rw [show q / 2 = 1 / 2 * q by ring]
  linarith

/-- The case `p ≥ 4`. -/
private lemma core4 {p : ℝ} (hp : 4 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : E2 → ℂ, ContDiff ℝ 1 u → HasCompactSupport u →
      (Ir u p).toReal ≤ c * (Ir u 2).toReal * (Dd u).toReal ^ ((p - 2) / 2) := by
  set Kc : ℝ≥0∞ := (eLpNormLESNormFDerivOneConst (volume : Measure E2) 2 : ℝ≥0∞) *
      ENNReal.ofReal (p / 2) with hKc
  have hKc_top : Kc ≠ ⊤ := by rw [hKc]; finiteness
  refine ⟨Kc.toReal ^ (p - 2), Real.rpow_nonneg ENNReal.toReal_nonneg _, fun u hu hc => ?_⟩
  have hq : 0 < p - 2 := by linarith
  have hN := (Ir_lt_top hu hc (by linarith : 0 < p)).ne
  have hA := (Ir_lt_top hu hc (by norm_num : (0 : ℝ) < 2)).ne
  have hB := (Ir_lt_top hu hc hq).ne
  have hD := (Dd_lt_top hu hc).ne
  by_cases hn0 : (Ir u p).toReal = 0
  · rw [hn0]; positivity
  have hn : 0 < (Ir u p).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn0)
  set l : ℝ := 2 / (p - 2) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hq]; linarith
  have hlq : l * (p - 2) = 2 := by rw [hl]; field_simp
  have hint := Ir_interp hu.continuous (a := 2) (b := p) (l := l) (by norm_num) (by linarith) hl0.le hl1
  have e : 2 * l + p * (1 - l) = p - 2 := by linarith
  rw [e] at hint
  have h1 := step1 hp hu hc
  have h2 : Ir u p ^ (1 / 2 : ℝ) ≤ Kc * ((Ir u 2 ^ l * Ir u p ^ (1 - l)) ^ (1 / 2 : ℝ) *
      Dd u ^ (1 / 2 : ℝ)) := by
    refine h1.trans ?_
    gcongr
  clear h1
  clear_value Kc
  have h3 := ENNReal.toReal_mono (by finiteness) h2
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h3
  exact alg_core ENNReal.toReal_nonneg hn ENNReal.toReal_nonneg ENNReal.toReal_nonneg hq hlq h3

/-- The shape of the estimate for all `p ≥ 2`. -/
private lemma core2 {p : ℝ} (hp : 2 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : E2 → ℂ, ContDiff ℝ 1 u → HasCompactSupport u →
      (Ir u p).toReal ≤ c * (Ir u 2).toReal * (Dd u).toReal ^ ((p - 2) / 2) := by
  rcases le_or_gt 4 p with h4 | h4
  · exact core4 h4
  obtain ⟨c4, hc4, H4⟩ := core4 (p := 4) le_rfl
  refine ⟨c4 ^ ((p - 2) / 2), Real.rpow_nonneg hc4 _, fun u hu hc => ?_⟩
  set m : ℝ := (4 - p) / 2 with hm
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have hm1 : m ≤ 1 := by rw [hm]; linarith
  have hint := Ir_interp hu.continuous (a := 2) (b := 4) (l := m) (by norm_num) (by norm_num) hm0 hm1
  have e : 2 * m + 4 * (1 - m) = p := by rw [hm]; ring
  rw [e] at hint
  have hA := (Ir_lt_top hu hc (by norm_num : (0 : ℝ) < 2)).ne
  have h44 := (Ir_lt_top hu hc (by norm_num : (0 : ℝ) < 4)).ne
  have hD := (Dd_lt_top hu hc).ne
  have h1 := ENNReal.toReal_mono (by finiteness) hint
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h1
  have h2 := H4 u hu hc
  norm_num at h2
  set a := (Ir u 2).toReal
  set d := (Dd u).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have h3 : (Ir u 4).toReal ^ (1 - m) ≤ (c4 * a * d) ^ (1 - m) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg h2 (by linarith)
  have e1 : 1 - m = (p - 2) / 2 := by rw [hm]; ring
  calc (Ir u p).toReal ≤ a ^ m * (Ir u 4).toReal ^ (1 - m) := h1
    _ ≤ a ^ m * (c4 * a * d) ^ (1 - m) := by gcongr
    _ = c4 ^ (1 - m) * a * d ^ (1 - m) := by
      rw [Real.mul_rpow (by positivity) hd, Real.mul_rpow hc4 ha]
      have : a ^ m * a ^ (1 - m) = a := by
        rw [← Real.rpow_add' ha (by linarith)]; simp
      calc _ = c4 ^ (1 - m) * (a ^ m * a ^ (1 - m)) * d ^ (1 - m) := by ring
        _ = _ := by rw [this]
    _ = _ := by rw [e1]

private lemma toReal_eLpNorm_eq {G : Type*} [NormedAddCommGroup G] (f : E2 → G) (hf : AEStronglyMeasurable f volume) {r : ℝ}
    (hr : 0 < r) :
    (eLpNorm f (ENNReal.ofReal r) volume).toReal = (∫⁻ x, ‖f x‖ₑ ^ r).toReal ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_rpow]
  exact hf

/-- **Gagliardo–Nirenberg inequality** on `ℝ²`: for `2 ≤ p < ∞` and `C¹` compactly supported `u`,
`‖u‖_{L^p} ≤ C_p ‖u‖_{L²}^{2/p} ‖Du‖_{L²}^{1-2/p}`. -/
theorem gagliardo_nirenberg_R2 {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ 1 u → HasCompactSupport u →
      (eLpNorm u (ENNReal.ofReal p) volume).toReal ≤
        C * (eLpNorm u 2 volume).toReal ^ (2 / p) *
          (eLpNorm (fun x => fderiv ℝ u x) 2 volume).toReal ^ (1 - 2 / p) := by
  obtain ⟨c, hc0, H⟩ := core2 hp
  have hp0 : 0 < p := by linarith
  refine ⟨c ^ (1 / p), fun u hu hc => ?_⟩
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have h7 := hu.continuous
  have h8 := hu.continuous_fderiv one_ne_zero
  have hA : (eLpNorm u (ENNReal.ofReal 2) volume).toReal = (Ir u 2).toReal ^ (1 / (2 : ℝ)) :=
    toReal_eLpNorm_eq u (by fun_prop) (r := 2) (by norm_num)
  have hD : (eLpNorm (fun x => fderiv ℝ u x) (ENNReal.ofReal 2) volume).toReal =
      (Dd u).toReal ^ (1 / (2 : ℝ)) :=
    toReal_eLpNorm_eq (fun x => fderiv ℝ u x) (by fun_prop) (r := 2) (by norm_num)
  rw [← h2] at hA hD
  rw [toReal_eLpNorm_eq u (by fun_prop) hp0, hA, hD]
  have hb := H u hu hc
  have ha : 0 ≤ (Ir u 2).toReal := ENNReal.toReal_nonneg
  have hd : 0 ≤ (Dd u).toReal := ENNReal.toReal_nonneg
  have hb' := Real.rpow_le_rpow ENNReal.toReal_nonneg hb (by positivity : (0 : ℝ) ≤ 1 / p)
  refine le_trans hb' (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hd _), Real.mul_rpow hc0 ha,
    ← Real.rpow_mul ha, ← Real.rpow_mul hd, ← Real.rpow_mul hd, mul_assoc, mul_assoc]
  have hp' : p ≠ 0 := hp0.ne'
  congr 3 <;> field_simp

end Magnetic
