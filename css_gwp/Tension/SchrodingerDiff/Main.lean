module

public import css_gwp.Tension.SchrodingerDiff.High
import css_gwp.Caloric.FrequencyEnvelope
import css_gwp.Caloric.MagneticPotential
import css_gwp.Caloric.LowHigh
import css_gwp.Caloric.SmoothExt
import css_gwp.Magnetic.ParabolicDifference
import css_gwp.Magnetic.Parabolic.Norms
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 6: the difference estimate for the Schrödinger tension field

`parabolic_difference` (`lem:diff-smooth`) applied to the equation for the Schrödinger tension
field. The bounds for the electric field, for its difference, and the envelope bounds for the
Schrödinger tension field and for the source of its equation enter as hypotheses of
`schr_diff_of_bounds`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The source of the equation for the Schrödinger tension field is smooth. -/
private theorem smooth_source (lam : ℝ) {S : ℝ} {A : HConn} {φ : HPlane → ℂ}
    {E : Fin 2 → HPlane → ℝ} (hA : ContDiffOn ℝ ∞ A (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) (hE : ∀ j, ContDiffOn ℝ ∞ (E j) (slab S)) :
    ContDiffOn ℝ ∞ (schrSource lam A φ E) (slab S) := by
  have hΩ := isOpen_slab S
  have hD : ∀ l, ContDiffOn ℝ ∞ (covD A (ex l) φ) (slab S) := fun l =>
    contDiffOn_covD hΩ hA hφ (ex l)
  have hEc : ∀ l, ContDiffOn ℝ ∞ (fun w => (E l w : ℂ)) (slab S) := fun l =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hE l)
  have hF : ∀ j l : Fin 2, ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ (curv A (ex l) (ex j)) z (ex l) : ℂ)) (slab S) := fun j l =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_fderiv_apply hΩ (contDiffOn_curv hΩ hA (ex l) (ex j)) (ex l))
  have hn : ContDiffOn ℝ ∞ (fun z => ∑ l, ‖covD A (ex l) φ z‖ ^ 2) (slab S) :=
    ContDiffOn.sum fun l _ => (hD l).norm_sq ℂ
  have hN : ContDiffOn ℝ ∞ (fun z => ((∑ l, ‖covD A (ex l) φ z‖ ^ 2 : ℝ) : ℂ)) (slab S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hn
  have hR : ∀ l, ContDiffOn ℝ ∞
      (fun z => (((starRingEnd ℂ) (φ z) * covD A (ex l) φ z).re : ℂ)) (slab S) := fun l =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn (Complex.reCLM.contDiff.comp_contDiffOn
      ((Complex.conjCLE.contDiff.comp_contDiffOn hφ :
        ContDiffOn ℝ ∞ (fun z => (starRingEnd ℂ) (φ z)) (slab S)).mul (hD l)))
  unfold schrSource
  refine ((contDiffOn_const.mul (ContDiffOn.sum fun l _ => (hEc l).mul (hD l))).sub
    (contDiffOn_const.mul (ContDiffOn.sum fun j _ =>
      (ContDiffOn.sum fun l _ => hF j l).mul (hD j)))).add
    (contDiffOn_const.mul ((hN.mul hφ).add
      (contDiffOn_const.mul (ContDiffOn.sum fun l _ => (hR l).mul (hD l)))))

/-- Raising the weight of `parNorm`. -/
private theorem parNorm_weight {s : ℝ} (hs : 0 < s) (A : HConn) (α β : ℝ) (n : ℕ) (p : ℝ≥0∞)
    (U : HPlane → ℂ) :
    parNorm A (α + β) n p U s = ENNReal.ofReal (s ^ α) * parNorm A β n p U s := by
  unfold parNorm
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs,
    add_assoc]

/-- The norm of a difference is at most the sum of the norms. -/
private theorem parNormDiff_le_add (A A' : HConn) (U U' : HPlane → ℂ) (s α : ℝ) (n : ℕ) :
    parNormDiff A A' α n 2 U U' s ≤ parNorm A α n 2 U s + parNorm A' α n 2 U' s := by
  unfold parNorm parNormDiff
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul' le_rfl (Finset.sum_le_sum fun J _ => eLpNorm_sub_le one_le_two)

/-- `∫₀^{s₀} s^{1/2} (1 + log^{1/2}(S/s)) ds/s ≤ 12 s₀^{1/2} log^{1/2}(S/s₀)`. -/
private theorem lintegral_low_le {S s₀ : ℝ} (hs₀ : 0 < s₀) (hsS : s₀ < S / 1000) (K : ℝ≥0)
    {F : ℝ → ℝ≥0∞} (hF : ∀ s ∈ Ioo 0 s₀,
      F s ≤ K * ENNReal.ofReal (s ^ (1 / 2 : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ)))) :
    ∫⁻ s in Ioo 0 s₀, F s * ENNReal.ofReal s⁻¹ ≤
      12 * K * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) := by
  set l : ℝ := Real.log (S / s₀) ^ (1 / 2 : ℝ) with hl
  have hlog := one_le_log_div hs₀ hsS
  have hl1 : 1 ≤ l := Real.one_le_rpow hlog (by norm_num)
  have hS : 0 < S := by linarith
  set c : ℝ := s₀ ^ (1 / 4 : ℝ) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg hs₀.le _
  set u : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) with hu
  set v : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (1 / 4 : ℝ)) with hv
  have hum : AEMeasurable u (volume.restrict (Ioo 0 s₀)) := by rw [hu]; fun_prop
  have hvm : AEMeasurable v (volume.restrict (Ioo 0 s₀)) := by rw [hv]; fun_prop
  set a : ℝ≥0 := Real.toNNReal (2 * l) with ha
  set b : ℝ≥0 := Real.toNNReal (2 * c) with hb
  have hpt : ∀ s ∈ Ioo 0 s₀, F s * ENNReal.ofReal s⁻¹ ≤
      (K * (a * u s + b * v s)) * ENNReal.ofReal s⁻¹ := by
    intro s hs
    refine mul_le_mul' ((hF s hs).trans (mul_le_mul' le_rfl ?_)) le_rfl
    have hs0 : 0 < s := hs.1
    have h1 : Real.log (S / s) ^ (1 / 2 : ℝ) ≤ l + 2 * (s₀ / s) ^ (1 / 4 : ℝ) := by
      have e : Real.log (S / s) = Real.log (S / s₀) + Real.log (s₀ / s) := by
        rw [← Real.log_mul (div_ne_zero hS.ne' hs₀.ne') (div_ne_zero hs₀.ne' hs0.ne')]
        congr 1
        field_simp
      have h2 : 0 ≤ Real.log (s₀ / s) := Real.log_nonneg (by
        rw [le_div_iff₀ hs0]
        linarith [hs.2])
      rw [e, hl, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have h3 : Real.sqrt (Real.log (S / s₀) + Real.log (s₀ / s)) ≤
          Real.sqrt (Real.log (S / s₀)) + Real.sqrt (Real.log (s₀ / s)) := by
        rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (by linarith),
          Real.sq_sqrt h2]
        have : 0 ≤ 2 * Real.sqrt (Real.log (S / s₀)) * Real.sqrt (Real.log (s₀ / s)) := by
          positivity
        linarith
      refine h3.trans (add_le_add le_rfl ?_)
      have h4 : Real.log (s₀ / s) ≤ (s₀ / s) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div (div_nonneg hs₀.le hs0.le) (by norm_num)
      rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.rpow_natCast ((s₀ / s) ^ _),
        ← Real.rpow_mul (div_nonneg hs₀.le hs0.le)]
      have h5 : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      have h6 : 0 ≤ (s₀ / s) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg hs₀.le hs0.le) _
      rw [h5]
      linarith
    have h7 : s ^ (1 / 2 : ℝ) * (s₀ / s) ^ (1 / 4 : ℝ) = c * s ^ (1 / 4 : ℝ) := by
      have e : s ^ (1 / 2 : ℝ) = s ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hs0]
        norm_num
      have h8 : s ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
      rw [e, Real.div_rpow hs₀.le hs0.le, ← hc]
      field_simp
    have hreal : s ^ (1 / 2 : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) ≤
        2 * l * s ^ (1 / 2 : ℝ) + 2 * c * s ^ (1 / 4 : ℝ) := by
      have h9 : 0 ≤ s ^ (1 / 2 : ℝ) := Real.rpow_nonneg hs0.le _
      calc s ^ (1 / 2 : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ))
          ≤ s ^ (1 / 2 : ℝ) * (2 * l + 2 * (s₀ / s) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) h9
        _ = 2 * l * s ^ (1 / 2 : ℝ) + 2 * (s ^ (1 / 2 : ℝ) * (s₀ / s) ^ (1 / 4 : ℝ)) := by
            ring
        _ = _ := by rw [h7]; ring
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    have h10 : 0 ≤ 2 * l := by linarith
    have h11 : 0 ≤ 2 * c := by linarith
    rw [ENNReal.ofReal_add (mul_nonneg h10 (Real.rpow_nonneg hs0.le _))
      (mul_nonneg h11 (Real.rpow_nonneg hs0.le _)), ENNReal.ofReal_mul h10,
      ENNReal.ofReal_mul h11]
    rfl
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
  have hm : AEMeasurable (fun s => (K : ℝ≥0∞) * (a * u s + b * v s))
      (volume.restrict (Ioo 0 s₀)) := ((hum.const_mul _).add (hvm.const_mul _)).const_mul _
  rw [← scaleNorm_one_eq hm]
  refine (scaleNorm_const_mul_le (g := fun s => (a : ℝ≥0∞) * u s + b * v s) K
    ((hum.const_mul _).add (hvm.const_mul _))).trans ?_
  have hA : scaleNorm (Ioo 0 s₀) 1 (fun s => (a : ℝ≥0∞) * u s) ≤
      a * (2 * ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ))) := by
    refine (scaleNorm_const_mul_le a hum).trans (mul_le_mul' le_rfl ?_)
    refine (scaleNorm_rpow_le (by norm_num) hs₀ le_rfl).trans_eq ?_
    norm_num
  have hB : scaleNorm (Ioo 0 s₀) 1 (fun s => (b : ℝ≥0∞) * v s) ≤
      b * (4 * ENNReal.ofReal c) := by
    refine (scaleNorm_const_mul_le b hvm).trans (mul_le_mul' le_rfl ?_)
    refine (scaleNorm_rpow_le (by norm_num) hs₀ le_rfl).trans_eq ?_
    rw [← hc]
    norm_num
  refine (mul_le_mul' le_rfl ((scaleNorm_add_le le_rfl _ _).trans (add_le_add hA hB))).trans ?_
  have hcc : c * c = s₀ ^ (1 / 2 : ℝ) := by
    rw [hc, ← Real.rpow_add hs₀]
    norm_num
  have e1 : (a : ℝ≥0∞) = 2 * ENNReal.ofReal l := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    rfl
  have e2 : (b : ℝ≥0∞) = 2 * ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    rfl
  have e3 : ENNReal.ofReal c * ENNReal.ofReal c = ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul hc0, hcc]
  have hL1 : 1 ≤ ENNReal.ofReal l := by rwa [ENNReal.one_le_ofReal]
  set z := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) with hz
  set L := ENNReal.ofReal l with hL
  calc (K : ℝ≥0∞) * (a * (2 * z) + b * (4 * ENNReal.ofReal c))
      = K * (4 * L * z + 8 * (ENNReal.ofReal c * ENNReal.ofReal c)) := by
        rw [e1, e2]
        ring
    _ ≤ K * (4 * L * z + 8 * (L * z)) := by
        rw [e3]
        exact mul_le_mul' le_rfl (add_le_add le_rfl
          (mul_le_mul' le_rfl (le_mul_of_one_le_left' hL1)))
    _ = 12 * K * L * z := by ring

/-! ### Bounds for one solution -/

/-- A bound of `lhs` by `C (‖φ(s)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹) c(s)` for every tension slice and every
frequency envelope `c` with constant `K`. -/
private def EnvBound (lam : ℝ) (K C : ℝ≥0)
    (lhs : HConn → (HPlane → ℂ) → (Fin 2 → HPlane → ℝ) → (HPlane → ℂ) → ℝ → ℝ≥0∞) : Prop :=
  ∀ (S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ)
    (Ψ : HPlane → ℂ) (c : ℝ → ℝ≥0∞) (s : ℝ), 0 < S → IsTensionSlice lam S X A φ E Ψ →
    IsFreqEnvelope K lam S X A φ c → s ∈ Ioo 0 S →
    lhs A φ E Ψ s ≤
      C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) * c s

/-- The two bounds which hold for every smooth solution on `(0, S)`. -/
private structure OneBounds (lam S : ℝ) (Kv Q Bc : ℝ≥0) : Prop where
  /-- `‖φ(s)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹ ≤ Q (1 + log^{1/2}(S/s))`. -/
  factor : ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S Y B ψ →
    ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => ψ (s, x)) ⊤ volume *
        (∑ j, eLpNorm (Y.Dφ j) 2 volume) + ENNReal.ofReal S⁻¹ ≤
      Q * ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ))
  /-- There is a bounded frequency envelope. -/
  envelope : ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S Y B ψ →
    ∃ c : ℝ → ℝ≥0∞, IsFreqEnvelope Kv lam S Y B ψ c ∧ ∀ s ∈ Ioo 0 S, c s ≤ Bc

private lemma exists_oneBounds {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) :
    ∃ Kv Q Bc : ℝ≥0, OneBounds lam S Kv Q Bc := by
  obtain ⟨Kv, hKv⟩ := isFreqEnvelope_freqEnv
  obtain ⟨cP, hcP⟩ := exists_scalar_top_bound lam S hlam hS
  set D : ℝ≥0 := Real.toNNReal (2 * S ^ (-(1 / 2) : ℝ)) with hD
  set Q : ℝ≥0 := cP * D + Real.toNNReal S⁻¹ with hQ
  set Bc : ℝ≥0 := 1 + 2 * Kv * Real.toNNReal ((1 / 2) / S) with hBc
  refine ⟨Kv, Q, Bc, ⟨fun Y B ψ hY s hs => ?_, fun Y B ψ hY =>
    ⟨_, hKv lam S Y B ψ hlam hY, fun s hs => ?_⟩⟩⟩
  · have hlog0 : 0 ≤ Real.log (S / s) := Real.log_nonneg (by
      rw [le_div_iff₀ hs.1]
      linarith [hs.2])
    have h1 : 1 ≤ ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) := by
      rw [ENNReal.one_le_ofReal]
      linarith [Real.rpow_nonneg hlog0 (1 / 2)]
    rw [hQ, ENNReal.coe_add, ENNReal.coe_mul, add_mul]
    refine add_le_add ?_ (le_mul_of_one_le_right' h1)
    refine (mul_le_mul' (hcP Y B ψ hY s hs) (hY.basic hlam).2.2.2.1).trans_eq ?_
    change (cP : ℝ≥0∞) * _ * D = _
    ring
  · have h1 := (hKv lam S Y B ψ hlam hY).le_fullEnergy (s := s) ⟨hs.1, hs.2.le⟩
    have h2 : Y.fullEnergy lam ≤ ENNReal.ofReal ((1 / 2) / S) := by
      have h3 := hY.mem
      unfold MemE at h3
      unfold FEConfig.fullEnergy
      refine le_trans ?_ h3.le
      rw [add_assoc]
      exact le_add_self
    set c := freqEnv lam S Y B ψ s
    have h4 : c ≤ 1 + c ^ 2 := by
      rcases le_total c 1 with hc | hc
      · exact hc.trans le_self_add
      · exact (le_self_pow₀ hc two_ne_zero).trans le_add_self
    refine h4.trans ?_
    rw [hBc, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_mul, ENNReal.coe_mul,
      ENNReal.coe_ofNat]
    exact add_le_add le_rfl (h1.trans (mul_le_mul' le_rfl h2))

/-- An envelope bound, with the factor and the envelope estimated. -/
private lemma OneBounds.envBound_le {lam S : ℝ} {Kv Q Bc C : ℝ≥0} (b : OneBounds lam S Kv Q Bc)
    (hS : 0 < S)
    {lhs : HConn → (HPlane → ℂ) → (Fin 2 → HPlane → ℝ) → (HPlane → ℂ) → ℝ → ℝ≥0∞}
    (h : EnvBound lam Kv C lhs) {Y : FEConfig} {B : HConn} {ψ Φ : HPlane → ℂ}
    {F : Fin 2 → HPlane → ℝ} (hY : IsTensionSlice lam S Y B ψ F Φ) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    lhs B ψ F Φ s ≤
      (C * Q * Bc : ℝ≥0) * ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) := by
  obtain ⟨c, hc, hcb⟩ := b.envelope Y B ψ hY.ext
  refine (h S Y B ψ F Φ c s hS hY hc hs).trans
    ((mul_le_mul' (mul_le_mul' le_rfl (b.factor Y B ψ hY.ext s hs)) (hcb s hs)).trans_eq ?_)
  push_cast
  ring

/-- `s^{5/8} (1 + log^{1/2}(S/s)) ≤ 4` for `0 < s < S < 1`. -/
private lemma rpow_mul_one_add_log_le {S s : ℝ} (hs0 : 0 < s) (hsS : s < S) (hS1 : S < 1) :
    s ^ (5 / 8 : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) ≤ 4 := by
  have hS : 0 < S := hs0.trans hsS
  have hs1 : s ≤ 1 := hsS.le.trans hS1.le
  have hx : 0 ≤ S / s := div_nonneg hS.le hs0.le
  have hlog0 : 0 ≤ Real.log (S / s) := Real.log_nonneg (by
    rw [le_div_iff₀ hs0]
    linarith)
  have h3 : Real.log (S / s) ^ (1 / 2 : ℝ) ≤ 1 + 2 * (S / s) ^ (1 / 2 : ℝ) := by
    have h4 : Real.log (S / s) ≤ (S / s) ^ (1 / 2 : ℝ) / (1 / 2) :=
      Real.log_le_rpow_div hx (by norm_num)
    have h5 : Real.log (S / s) ^ (1 / 2 : ℝ) ≤ 1 + Real.log (S / s) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith only [hlog0])]
      nlinarith only [hlog0]
    linarith only [h4, h5]
  have h6 : s ^ (5 / 8 : ℝ) * (S / s) ^ (1 / 2 : ℝ) ≤ 1 := by
    have e1 : s ^ (5 / 8 : ℝ) = s ^ (1 / 8 : ℝ) * s ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hs0]
      norm_num
    have e2 : s ^ (1 / 2 : ℝ) * (S / s) ^ (1 / 2 : ℝ) = S ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow hs0.le hx, mul_div_cancel₀ S hs0.ne']
    rw [e1, mul_assoc, e2]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hS.le _)
      (Real.rpow_le_one hs0.le hs1 (by norm_num))).trans
      (Real.rpow_le_one hS.le hS1.le (by norm_num))
  have h7 : s ^ (5 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hs0.le hs1 (by norm_num)
  have h8 : 0 ≤ s ^ (5 / 8 : ℝ) := Real.rpow_nonneg hs0.le _
  calc s ^ (5 / 8 : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ))
      ≤ s ^ (5 / 8 : ℝ) * (2 + 2 * (S / s) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h3]) h8
    _ = 2 * s ^ (5 / 8 : ℝ) + 2 * (s ^ (5 / 8 : ℝ) * (S / s) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 4 := by linarith only [h6, h7]

/-- The derivatives of the Schrödinger tension field with the weight `s^{1/8}` are uniformly
bounded. -/
private lemma exists_supNorm_tension_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N : ℕ)
    {Kv Q Bc : ℝ≥0} (b : OneBounds lam S Kv Q Bc) (cΨ : ℕ → ℝ≥0)
    (hcΨ : ∀ n, EnvBound lam Kv (cΨ n) (fun A _ _ Ψ s => parNorm A (-(1 / 2)) n 2 Ψ s)) :
    ∃ K0 : ℝ≥0, 0 < K0 ∧ ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ)
      (E E' : Fin 2 → HPlane → ℝ) (Ψ Ψ' : HPlane → ℂ), IsTensionSlice lam S X A φ E Ψ →
      IsTensionSlice lam S X' A' φ' E' Ψ' → ∀ m < N + 4,
      supNorm (Ioo 0 S) (parNorm A (1 / 8) m 2 Ψ) +
        supNorm (Ioo 0 S) (parNorm A' (1 / 8) m 2 Ψ') ≤ K0 := by
  refine ⟨(∑ m ∈ Finset.range (N + 4), cΨ m * Q * Bc * 4) * 2 + 1, by positivity,
    fun X X' A A' φ φ' E E' Ψ Ψ' h h' m hm => ?_⟩
  have hΨb : ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ) (F : Fin 2 → HPlane → ℝ)
      (Φ : HPlane → ℂ), IsTensionSlice lam S Y B ψ F Φ →
      supNorm (Ioo 0 S) (parNorm B (1 / 8) m 2 Φ) ≤ (cΨ m * Q * Bc * 4 : ℝ≥0) := by
    intro Y B ψ F Φ hY
    refine iSup₂_le fun s hs => ?_
    have hs0 : 0 < s := hs.1
    have e : (1 : ℝ) / 8 = 5 / 8 + -(1 / 2) := by norm_num
    rw [e, parNorm_weight hs0]
    refine (mul_le_mul' le_rfl (b.envBound_le hS (hcΨ m) hY hs)).trans ?_
    have hw : ENNReal.ofReal (s ^ (5 / 8 : ℝ)) *
        ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) ≤ 4 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _), ← ENNReal.ofReal_ofNat 4]
      exact ENNReal.ofReal_le_ofReal
        (rpow_mul_one_add_log_le hs0 hs.2 (hY.ext.basic hlam).2.1)
    rw [mul_left_comm, ENNReal.coe_mul _ 4, ENNReal.coe_ofNat]
    exact mul_le_mul' le_rfl hw
  have h1 : (cΨ m * Q * Bc * 4 : ℝ≥0) ≤ ∑ m ∈ Finset.range (N + 4), cΨ m * Q * Bc * 4 :=
    Finset.single_le_sum (f := fun m => cΨ m * Q * Bc * 4) (fun _ _ => zero_le)
      (Finset.mem_range.2 hm)
  refine (add_le_add (hΨb X A φ E Ψ h) (hΨb X' A' φ' E' Ψ' h')).trans ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, mul_two]
  exact le_add_right (add_le_add h1 h1)

/-- The `L²` norm of the electric field at the heat-time `s₀ / 2`. -/
private lemma eLpNorm_elec_half_le {lam S s₀ : ℝ} (hS : 0 < S) {Kv Q Bc cel : ℝ≥0}
    (b : OneBounds lam S Kv Q Bc)
    (hcel : ∀ (S : ℝ) (X : FEConfig)
      (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ) (s : ℝ) (p : ℝ≥0∞),
      0 < S → IsTensionSlice lam S X A φ E Ψ → s ∈ Ioo 0 S → 2 ≤ p →
      ∑ j, parNorm 0 (1 / 2 - (p⁻¹).toReal) 0 p (fun z => (E j z : ℂ)) s ≤
        cel * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
          ENNReal.ofReal S⁻¹))
    (hs₀ : 0 < s₀) (hsS : s₀ < S / 1000) {Y : FEConfig} {B : HConn} {ψ Φ : HPlane → ℂ}
    {F : Fin 2 → HPlane → ℝ} (hY : IsTensionSlice lam S Y B ψ F Φ) (j : Fin 2) :
    eLpNorm (fun x : Plane => F j (s₀ / 2, x)) 2 volume ≤
      (cel * Q * 3 : ℝ≥0) * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) := by
  set l : ℝ := Real.log (S / s₀) ^ (1 / 2 : ℝ) with hl
  have hlog := one_le_log_div hs₀ hsS
  have hl1 : 1 ≤ l := Real.one_le_rpow hlog (by norm_num)
  have hr0 : 0 < s₀ / 2 := by positivity
  have hr : s₀ / 2 ∈ Ioo 0 S := ⟨hr0, by linarith⟩
  have h1 := hcel S Y B ψ F Φ (s₀ / 2) 2 hS hY hr le_rfl
  have h2 : (1 : ℝ) / 2 - ((2 : ℝ≥0∞)⁻¹).toReal = 0 := by simp
  rw [h2] at h1
  have h3 : eLpNorm (fun x : Plane => F j (s₀ / 2, x)) 2 volume ≤
      ∑ j, parNorm 0 0 0 2 (fun z => (F j z : ℂ)) (s₀ / 2) := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun j => parNorm 0 0 0 2 (fun z => (F j z : ℂ)) (s₀ / 2)) (fun _ _ => zero_le)
      (Finset.mem_univ j))
    have hc : Continuous fun x : Plane => F j (s₀ / 2, x) :=
      (contDiff_slice (hY.smooth_E j) hr).continuous
    have e : parNorm 0 0 0 2 (fun z => (F j z : ℂ)) (s₀ / 2) =
        eLpNorm (fun x : Plane => (F j (s₀ / 2, x) : ℂ)) 2 volume := by
      unfold parNorm
      rw [Fintype.sum_unique]
      simp
    rw [e]
    exact eLpNorm_congr_norm_ae hc.aestronglyMeasurable
      (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)
  refine h3.trans (h1.trans ?_)
  refine (mul_le_mul' le_rfl (b.factor Y B ψ hY.ext _ hr)).trans ?_
  have h4 : ENNReal.ofReal (1 + Real.log (S / (s₀ / 2)) ^ (1 / 2 : ℝ)) ≤
      3 * ENNReal.ofReal l := by
    have h5 : Real.log (S / (s₀ / 2)) ^ (1 / 2 : ℝ) ≤ 2 * l := by
      have e1 : S / (s₀ / 2) = 2 * (S / s₀) := by
        field_simp
      have e2 : Real.log (S / (s₀ / 2)) ≤ 4 * Real.log (S / s₀) := by
        rw [e1, Real.log_mul two_ne_zero (div_ne_zero hS.ne' hs₀.ne')]
        have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
        linarith
      have e3 : 0 ≤ Real.log (S / (s₀ / 2)) := Real.log_nonneg (by
        rw [le_div_iff₀ hr0]
        linarith)
      refine (Real.rpow_le_rpow e3 e2 (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by linarith), ← hl, ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h4)).trans_eq ?_
  push_cast
  ring

/-! ### The difference of the sources -/

/-- The `L¹_{ds/s} (0, S)` norm, split at `s₀`: below `s₀` a pointwise bound, above `s₀` a bound
of the integral. -/
private lemma scaleNorm_one_le_of_split {S s₀ : ℝ} (hs₀ : 0 < s₀) (hsS : s₀ < S / 1000)
    {F : ℝ → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict (Ioo 0 S))) {Ks cH : ℝ≥0}
    {d' : ℝ≥0∞} (hd' : ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) ≤ d')
    (hlow : ∀ s ∈ Ioo 0 s₀,
      F s ≤ (2 * Ks : ℝ≥0) *
        ENNReal.ofReal (s ^ (1 / 2 : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ))))
    (hhigh : ∫⁻ s in Ico s₀ S, F s * ENNReal.ofReal s⁻¹ ≤
      cH * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * d') :
    scaleNorm (Ioo 0 S) 1 F ≤
      (24 * Ks + cH : ℝ≥0) * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * d' := by
  have hs₀S : s₀ < S := by linarith
  rw [scaleNorm_one_eq hF, ← Ioo_union_Ico_eq_Ioo hs₀ hs₀S.le]
  refine (lintegral_union_le _ _ _).trans ?_
  have h1 := (lintegral_low_le hs₀ hsS (2 * Ks) hlow).trans (mul_le_mul' le_rfl hd')
  refine (add_le_add h1 hhigh).trans_eq ?_
  push_cast
  ring

/-- The `L¹_{ds/s}` norms of the differences of the sources. -/
private lemma exists_scaleNorm_source_diff_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S)
    (N M : ℕ) {Kv Q Bc cel : ℝ≥0} (b : OneBounds lam S Kv Q Bc)
    (hcel : ∀ (S : ℝ) (X : FEConfig)
      (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ) (s : ℝ) (p : ℝ≥0∞),
      0 < S → IsTensionSlice lam S X A φ E Ψ → s ∈ Ioo 0 S → 2 ≤ p →
      ∑ j, parNorm 0 (1 / 2 - (p⁻¹).toReal) 0 p (fun z => (E j z : ℂ)) s ≤
        cel * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
          ENNReal.ofReal S⁻¹))
    (cD : ℕ → ℝ≥0) (hcD : ∀ (n : ℕ)
      (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (E E' : Fin 2 → HPlane → ℝ)
      (Ψ Ψ' : HPlane → ℂ) (s₀ : ℝ), IsTensionSlice lam S X A φ E Ψ →
      IsTensionSlice lam S X' A' φ' E' Ψ' → 0 < s₀ → s₀ < S / 1000 →
      scaleNorm (Ioo 0 S) 2
          (fun s => ∑ j, parNorm 0 (1 / 2) n 2 (fun z => ((E j z - E' j z : ℝ) : ℂ)) s) ≤
        cD n * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ'))
    (cN : ℕ → ℝ≥0) (hcN : ∀ n, EnvBound lam Kv (cN n)
      (fun A φ E _ s => parNorm A (1 / 2) n 2 (schrSource lam A φ E) s)) :
    ∃ CN : ℝ≥0, ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ)
      (E E' : Fin 2 → HPlane → ℝ) (Ψ Ψ' : HPlane → ℂ) (s₀ : ℝ) (m : ℕ),
      IsTensionSlice lam S X A φ E Ψ → IsTensionSlice lam S X' A' φ' E' Ψ' → 0 < s₀ →
      s₀ < S / 1000 → m < N + 2 →
      scaleNorm (Ioo 0 S) 1 (parNormDiff A A' 1 m 2 (schrSource lam A φ E)
          (schrSource lam A' φ' E')) ≤
        CN * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  obtain ⟨cH, hcH⟩ := exists_lintegral_schrSource_diff_high (S := S) hlam hS N M (cel * Q * 3)
    (∑ a ∈ Finset.range (N + 2), cD a)
  set Ks : ℝ≥0 := ∑ m ∈ Finset.range (N + 2), cN m * Q * Bc with hKs
  refine ⟨24 * Ks + cH, fun X X' A A' φ φ' E E' Ψ Ψ' s₀ m h h' hs₀ hsS hm => ?_⟩
  -- the bound of one source, with the weight `s`
  have hNb : ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ) (F : Fin 2 → HPlane → ℝ)
      (Φ : HPlane → ℂ), IsTensionSlice lam S Y B ψ F Φ → ∀ s ∈ Ioo 0 S,
      parNorm B 1 m 2 (schrSource lam B ψ F) s ≤
        Ks * ENNReal.ofReal (s ^ (1 / 2 : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ))) := by
    intro Y B ψ F Φ hY s hs
    have e : (1 : ℝ) = 1 / 2 + 1 / 2 := by norm_num
    conv_lhs => rw [e]
    rw [parNorm_weight hs.1]
    refine (mul_le_mul' le_rfl (b.envBound_le hS (hcN m) hY hs)).trans ?_
    have h3 : (cN m * Q * Bc : ℝ≥0) ≤ Ks :=
      Finset.single_le_sum (f := fun m => cN m * Q * Bc) (fun _ _ => zero_le)
        (Finset.mem_range.2 hm)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), mul_left_comm]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 h3) le_rfl
  have hdE : ∀ a ≤ N + 1, scaleNorm (Ioo 0 S) 2
        (fun s => ∑ j, parNorm 0 (1 / 2) a 2 (fun z => ((E j z - E' j z : ℝ) : ℂ)) s) ≤
      (∑ a ∈ Finset.range (N + 2), cD a : ℝ≥0) *
        ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
    intro a ha
    refine (hcD a X X' A A' φ φ' E E' Ψ Ψ' s₀ h h' hs₀ hsS).trans ?_
    refine mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl) le_rfl
    exact Finset.single_le_sum (f := cD) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  obtain ⟨T, hST, hf, hf'⟩ := h.ext.common_flow h'.ext
  have hflow := hf.mono hST.le
  have hflow' := hf'.mono hST.le
  have hNs : ContDiffOn ℝ ∞ (schrSource lam A φ E) (slab S) :=
    smooth_source lam hflow.ym.smooth hflow.smooth h.smooth_E
  have hNs' : ContDiffOn ℝ ∞ (schrSource lam A' φ' E') (slab S) :=
    smooth_source lam hflow'.ym.smooth hflow'.smooth h'.smooth_E
  refine scaleNorm_one_le_of_split hs₀ hsS
    (aemeasurable_parNormDiff hflow.ym.smooth hflow'.ym.smooth hNs hNs' _ _ _) le_self_add
    (fun s hs => ?_) (hcH X X' A A' φ φ' E E' Ψ Ψ' s₀ m h h' hs₀ hsS (by omega)
      (eLpNorm_elec_half_le hS b hcel hs₀ hsS h') hdE)
  have hsS' : s ∈ Ioo 0 S := ⟨hs.1, by linarith [hs.2]⟩
  refine (parNormDiff_le_add A A' _ _ s 1 m).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, two_mul, add_mul]
  exact add_le_add (hNb X A φ E Ψ h s hsS') (hNb X' A' φ' E' Ψ' h' s hsS')

/-- The term of the difference estimate which involves the differences of the data. -/
private lemma data_term_le {S : ℝ} (hS : 0 < S) (hS1 : S < 1) (K0 cd : ℝ≥0)
    {α β G L d' : ℝ≥0∞} (h : α + G ≤ cd * L * d') :
    ENNReal.ofReal (S ^ (1 / 8 : ℝ)) * K0 *
        (α + ENNReal.ofReal (S ^ (1 / 4 : ℝ)) * β * α + ENNReal.ofReal (S ^ (1 / 4 : ℝ)) * G) ≤
      (K0 * cd : ℝ≥0) * (1 + β) * L * d' := by
  have hp : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal (S ^ r) ≤ 1 := fun r hr =>
    ENNReal.ofReal_le_one.2 (Real.rpow_le_one hS.le hS1.le hr)
  have h1 : α + ENNReal.ofReal (S ^ (1 / 4 : ℝ)) * β * α +
      ENNReal.ofReal (S ^ (1 / 4 : ℝ)) * G ≤ (1 + β) * (α + G) := by
    have h2 := hp (1 / 4) (by norm_num)
    refine (add_le_add (add_le_add le_rfl (mul_le_mul' (mul_le_of_le_one_left' h2) le_rfl))
      (mul_le_of_le_one_left' h2)).trans ?_
    rw [add_mul, one_mul, mul_add]
    calc α + β * α + G = (α + G) + β * α := by ring
      _ ≤ (α + G) + (β * α + β * G) := add_le_add le_rfl le_self_add
  refine (mul_le_mul' (mul_le_of_le_one_left' (hp (1 / 8) (by norm_num)))
    (h1.trans (mul_le_mul' le_rfl h))).trans_eq ?_
  push_cast
  ring

/-- The difference estimate for the Schrödinger tension field, given (i) the `L²` bound for the
electric field, (ii) the bound for the difference of the electric fields, (iii) the envelope bound
for the source and (iv) the envelope bound for the Schrödinger tension field. -/
theorem schr_diff_of_bounds {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ)
    (helec : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
      (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ) (s : ℝ) (p : ℝ≥0∞),
      0 < S → IsTensionSlice lam S X A φ E Ψ → s ∈ Ioo 0 S → 2 ≤ p →
      ∑ j, parNorm 0 (1 / 2 - (p⁻¹).toReal) 0 p (fun z => (E j z : ℂ)) s ≤
        C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
          ENNReal.ofReal S⁻¹))
    (hdiff : ∀ n : ℕ, ∃ C : ℝ≥0,
      ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (E E' : Fin 2 → HPlane → ℝ)
      (Ψ Ψ' : HPlane → ℂ) (s₀ : ℝ), IsTensionSlice lam S X A φ E Ψ →
      IsTensionSlice lam S X' A' φ' E' Ψ' → 0 < s₀ → s₀ < S / 1000 →
      scaleNorm (Ioo 0 S) 2
          (fun s => ∑ j, parNorm 0 (1 / 2) n 2 (fun z => ((E j z - E' j z : ℝ) : ℂ)) s) ≤
        C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ'))
    (hsrc : ∀ (K : ℝ≥0) (n : ℕ), ∃ C : ℝ≥0,
      ∀ (S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ)
      (Ψ : HPlane → ℂ) (c : ℝ → ℝ≥0∞) (s : ℝ), 0 < S → IsTensionSlice lam S X A φ E Ψ →
      IsFreqEnvelope K lam S X A φ c → s ∈ Ioo 0 S →
      parNorm A (1 / 2) n 2 (schrSource lam A φ E) s ≤
        C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
          ENNReal.ofReal S⁻¹) * c s)
    (hschr : ∀ (K : ℝ≥0) (n : ℕ), ∃ C : ℝ≥0,
      ∀ (S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ)
      (Ψ : HPlane → ℂ) (c : ℝ → ℝ≥0∞) (s : ℝ), 0 < S → IsTensionSlice lam S X A φ E Ψ →
      IsFreqEnvelope K lam S X A φ c → s ∈ Ioo 0 S →
      parNorm A (-(1 / 2)) n 2 Ψ s ≤
        C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
          ENNReal.ofReal S⁻¹) * c s) :
    ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) (E E' : Fin 2 → HPlane → ℝ)
    (Ψ Ψ' : HPlane → ℂ) (s₀ : ℝ) (n : ℕ), IsTensionSlice lam S X A φ E Ψ →
    IsTensionSlice lam S X' A' φ' E' Ψ' → 0 < s₀ → s₀ < S / 1000 → n ≤ N + 1 →
    supNorm (Ioo 0 S) (parNormDiff A A' 0 n 2 Ψ Ψ') +
        scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (n + 1) 2 Ψ Ψ') ≤
      C * (1 + ∑ k, (eLpNorm (X.a k) 4 volume + eLpNorm (X'.a k) 4 volume)) *
        ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  obtain ⟨cel, hcel⟩ := helec
  choose cD hcD using hdiff
  -- Step 1: bounds for one solution
  obtain ⟨Kv, Q, Bc, b⟩ := exists_oneBounds hlam hS
  choose cN hcN using hsrc Kv
  choose cΨ hcΨ using hschr Kv
  -- Step 2: the tension fields, and the differences of their sources
  obtain ⟨K0, hK0pos, hK0⟩ := exists_supNorm_tension_le hlam hS N b cΨ hcΨ
  obtain ⟨CN, hCN⟩ :=
    exists_scaleNorm_source_diff_le hlam hS N M b hcel cD (fun n => hcD n) cN hcN
  -- Step 3: the constants
  choose cpd hcpd using parabolic_difference
  obtain ⟨cd, hcd⟩ := distA_le_distE0 (S := S) hlam N M
  set Cp : ℝ≥0 := ∑ n ∈ Finset.range (N + 2), cpd n with hCp
  refine ⟨Cp * ((N + 2 : ℕ) * CN + K0 * cd),
    fun X X' A A' φ φ' E E' Ψ Ψ' s₀ n h h' hs₀ hsS hn => ?_⟩
  set d := distE0 N M S X X' A A' φ φ' with hd
  set L := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  set d' := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + d with hd'
  -- Step 4: the difference estimate for the covariant heat equation
  obtain ⟨T, hST, hf, hf'⟩ := h.ext.common_flow h'.ext
  have hflow := hf.mono hST.le
  have hflow' := hf'.mono hST.le
  have hweak : ∀ j k, HasWeakDeriv univ (e j) (fun x => X.a k x - X'.a k x)
      (fun x => X.da j k x - X'.da j k x) := fun j k => (X.weak_da j k).sub (X'.weak_da j k)
  have hmain := hcpd n S A A' X.F X'.F X.a X'.a (fun j k x => X.da j k x - X'.da j k x) Ψ Ψ'
    (schrSource lam A φ E) (schrSource lam A' φ' E') 0 0 K0 hS hK0pos hflow.ym hflow'.ym
    hflow.caloric hflow'.caloric hflow.mag hflow'.mag (h.ext.basic hlam).2.2.1
    (h'.ext.basic hlam).2.2.1 hflow.trace_a hflow'.trace_a hweak h.smooth_Ψ h'.smooth_Ψ
    h.eq_Ψ h'.eq_Ψ h.trace_Ψ h'.trace_Ψ
    (fun m hm => hK0 X X' A A' φ φ' E E' Ψ Ψ' h h' m (by omega))
  refine hmain.trans ?_
  set α : ℝ≥0∞ := ∑ k, eLpNorm (fun x => X.a k x - X'.a k x) 4 volume with hα
  set β : ℝ≥0∞ := ∑ k, (eLpNorm (X.a k) 4 volume + eLpNorm (X'.a k) 4 volume) with hβ
  set G : ℝ≥0∞ := ∑ j, ∑ k, eLpNorm (fun x => X.da j k x - X'.da j k x) 2 volume with hG
  have h0 : eLpNorm (fun x : Plane => (0 : Plane → ℂ) x - (0 : Plane → ℂ) x) 2 volume = 0 := by
    simp
  -- Step 5: the sources
  have hsum : ∑ m ∈ Finset.range (n + 1), scaleNorm (Ioo 0 S) 1
        (parNormDiff A A' 1 m 2 (schrSource lam A φ E) (schrSource lam A' φ' E')) ≤
      ((N + 2 : ℕ) * CN : ℝ≥0) * (1 + β) * L * d' := by
    refine (Finset.sum_le_sum fun m hm => hCN X X' A A' φ φ' E E' Ψ Ψ' s₀ m h h' hs₀ hsS
      (by have := Finset.mem_range.1 hm; omega)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.coe_mul,
      ENNReal.coe_natCast, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul' (by exact_mod_cast Nat.add_le_add_right hn 1) (mul_le_mul' le_rfl ?_)
    exact le_mul_of_one_le_left' le_self_add
  -- Step 6: the data, and collecting the constants
  have hdata := data_term_le hS (h.ext.basic hlam).2.1 K0 cd (α := α) (β := β) (G := G)
    (L := L) (d' := d') (hcd X X' A A' φ φ' s₀ h.ext h'.ext hs₀ hsS)
  rw [h0, zero_add]
  have hCpn : (cpd n : ℝ≥0∞) ≤ Cp := ENNReal.coe_le_coe.2
    (Finset.single_le_sum (f := cpd) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega)))
  refine (mul_le_mul' hCpn (add_le_add hsum hdata)).trans_eq ?_
  push_cast
  ring

end Magnetic
