module

public import css_gwp.Difference.Defs
public import css_gwp.Difference.Main.Full
import css_gwp.Difference.Distance
import css_gwp.Difference.Gronwall
import css_gwp.Energy.Envelope
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 10: propagation of low and high frequency differences, and weak continuity

* `high_diff`, `low_diff`: Proposition 10.4, (10.6) and (10.7)
  (`css_gwp.Difference.Main.HighLow`).
* `sqDistE0_ineq`: (10.4) (`css_gwp.Difference.Main.Full`).
* `weak_continuity`: Theorem 10.1.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `log 2000 ≤ 8`. -/
private lemma main_log_le : Real.log 2000 ≤ 8 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [h2]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 8)

/-- With the cut-off `σ = S min(y, 1/2000)`, the logarithm `log(S/σ)` is bounded by
`8 log(1/y)` if `y ≤ e⁻¹`. -/
private lemma main_log_cut {S y : ℝ} (hS : 0 < S) (hy : 0 < y) (hy1 : y ≤ Real.exp (-1)) :
    Real.log (S / (S * min y (1 / 2000))) ≤ 8 * Real.log (1 / y) := by
  have h1 : 1 ≤ Real.log (1 / y) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hy hy1
    rw [Real.log_exp] at this
    linarith only [this]
  have e1 : S / (S * min y (1 / 2000)) = 1 / min y (1 / 2000) := by
    rw [← div_div, div_self hS.ne']
  rw [e1]
  rcases le_total y (1 / 2000) with h | h
  · rw [min_eq_left h]
    linarith only [h1]
  · rw [min_eq_right h, one_div_one_div]
    linarith only [h1, main_log_le]

/-! ### The time horizon -/

/-- The time `T(d) = (1 + log log(1/d²) / κ)^{1/2} - 1` up to which the estimate is proved. -/
private noncomputable def mainHorizon (κ d : ℝ) : ℝ :=
  Real.sqrt (1 + Real.log (Real.log (1 / d ^ 2)) / κ) - 1

/-- `log log(1/d²)` is positive for small `d`. -/
private lemma main_loglog_pos {d : ℝ} (hd : 0 < d) (hd2 : d ^ 2 ≤ 1 / 9000) :
    0 < Real.log (Real.log (1 / d ^ 2)) := by
  have hd0 : 0 < d ^ 2 := pow_pos hd 2
  refine Real.log_pos ?_
  rw [Real.lt_log_iff_exp_lt (one_div_pos.2 hd0)]
  refine lt_of_lt_of_le (b := 9000) (lt_trans Real.exp_one_lt_d9 (by norm_num)) ?_
  rw [le_div_iff₀ hd0]
  linarith only [hd2]

/-- The horizon is positive for small `d`. -/
private lemma main_horizon_pos {κ d : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hd2 : d ^ 2 ≤ 1 / 9000) :
    0 < mainHorizon κ d := by
  have h1 : 1 < Real.sqrt (1 + Real.log (Real.log (1 / d ^ 2)) / κ) := by
    rw [Real.lt_sqrt zero_le_one, one_pow]
    linarith only [div_pos (main_loglog_pos hd hd2) hκ]
  exact sub_pos.2 h1

/-- The horizon tends to infinity as `d → 0`. -/
private lemma main_horizon_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (mainHorizon κ) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun d : ℝ => d ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun d : ℝ => d ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
      exact pow_pos hd 2
  have h2 : Tendsto (fun d : ℝ => Real.log (Real.log (1 / d ^ 2))) (𝓝[>] 0) atTop := by
    refine Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ?_)
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp h1
  have h3 := tendsto_atTop_add_const_left _ (1 : ℝ) (h2.atTop_div_const hκ)
  exact tendsto_atTop_add_const_right _ (-1) (Real.tendsto_sqrt_atTop.comp h3)

/-- Up to the horizon, `κ (T + T²/2)` is at most half of `log log(1/d²)`. -/
private lemma main_horizon_integral {κ d T : ℝ} (hκ : 0 < κ) (hd : 0 < d)
    (hd2 : d ^ 2 ≤ 1 / 9000) (hT : 0 < T) (h : T ≤ mainHorizon κ d) :
    κ * (T + T ^ 2 / 2) ≤ Real.log (Real.log (1 / d ^ 2)) / 2 := by
  have hΛ := main_loglog_pos hd hd2
  set Λ := Real.log (Real.log (1 / d ^ 2)) with hΛd
  have h4 : Real.sqrt (1 + Λ / κ) ^ 2 = 1 + Λ / κ :=
    Real.sq_sqrt (by linarith only [div_pos hΛ hκ])
  have h3 : κ * (mainHorizon κ d + mainHorizon κ d ^ 2 / 2) = Λ / 2 := by
    have h5 : mainHorizon κ d + mainHorizon κ d ^ 2 / 2 =
        (Real.sqrt (1 + Λ / κ) ^ 2 - 1) / 2 := by
      rw [mainHorizon, ← hΛd]; ring
    rw [h5, h4]
    field_simp
    ring
  rw [← h3]
  refine mul_le_mul_of_nonneg_left (add_le_add h ?_) hκ.le
  linarith only [pow_le_pow_left₀ hT.le h 2]

/-- The smallness conditions of the nonlinear Gronwall inequality hold for the initial value
`d² + ε`, for all small `ε > 0`. For `d = 0` there is no restriction on `T`. -/
private lemma main_eventually_small {κ d T : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hd : 0 ≤ d)
    (hd2 : d ^ 2 ≤ 1 / 9000) (hTd : 0 < d → T ≤ mainHorizon κ d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), d ^ 2 + ε < Real.exp (-1) ∧
      κ * (T + T ^ 2 / 2) < Real.log (Real.log (1 / (d ^ 2 + ε))) := by
  have hpos : Tendsto (fun ε : ℝ => d ^ 2 + ε) (𝓝[>] 0) (𝓝 (d ^ 2)) := by
    have : Tendsto (fun ε : ℝ => d ^ 2 + ε) (𝓝 0) (𝓝 (d ^ 2 + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have he1 : d ^ 2 < Real.exp (-1) := by
    refine hd2.trans_lt ?_
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  refine (hpos.eventually_lt_const he1).and ?_
  rcases hd.eq_or_lt with hz | hdpos
  · have h1 : Tendsto (fun ε : ℝ => Real.log (Real.log (1 / (d ^ 2 + ε)))) (𝓝[>] 0) atTop := by
      refine Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ?_)
      rw [← hz]
      simp only [zero_pow two_ne_zero, zero_add, one_div]
      exact tendsto_inv_nhdsGT_zero
    exact h1.eventually_gt_atTop _
  · have hd20 : 0 < d ^ 2 := pow_pos hdpos 2
    have hΛ0 := main_loglog_pos hdpos hd2
    have h1 := main_horizon_integral hκ hdpos hd2 hT (hTd hdpos)
    have hcont : ContinuousAt (fun y : ℝ => Real.log (Real.log (1 / y))) (d ^ 2) := by
      have h2 : (1 : ℝ) / d ^ 2 ≠ 0 := (one_div_pos.2 hd20).ne'
      have h3 : Real.log (1 / d ^ 2) ≠ 0 := by
        intro h0
        rw [h0, Real.log_zero] at hΛ0
        exact lt_irrefl _ hΛ0
      exact ((continuousAt_const.div continuousAt_id hd20.ne').log h2).log h3
    exact (hcont.tendsto.comp hpos).eventually_const_lt (h1.trans_lt (by linarith only [hΛ0]))

/-! ### The differential inequality -/

/-- The integral inequality satisfied by `q = dist²`: for every cut-off `σ ∈ (0, S/1000)` and every
integrable majorant `ψ` of `(m + 1 + r) log(S/σ) (σ + q)`, the increment of `q` is at most
`C ∫ ψ`. Here `m` bounds the Gauss tension fields. -/
private def MainIneq (q : ℝ → ℝ) (C : ℝ≥0) (S T m : ℝ) : Prop :=
  ∀ σ ψ : ℝ → ℝ, (∀ r ∈ Ioo 0 T, 0 < σ r ∧ σ r < S / 1000) →
    ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, IntegrableOn ψ (Ioo (min t₁ t₂) (max t₁ t₂)) →
    (∀ r ∈ Ioo (min t₁ t₂) (max t₁ t₂), 0 ≤ ψ r ∧
      (m + 1 + r) * Real.log (S / σ r) * (σ r + q r) ≤ ψ r) →
    q t₂ ≤ q t₁ + C * ∫ r in Ioo (min t₁ t₂) (max t₁ t₂), ψ r

/-- Passage from the inequality for the extended distance `Q` to the one for its real part `q`,
when the Gauss tension fields `g` are bounded by `m`. -/
private lemma main_real_ineq {Q g : ℝ → ℝ≥0∞} {q σ ψ : ℝ → ℝ} {C : ℝ≥0} {S T m t₁ t₂ : ℝ}
    (hS : 0 < S) (hm : 0 ≤ m) (hQq : ∀ r ∈ Icc 0 T, Q r = ENNReal.ofReal (q r))
    (hq0 : ∀ r, 0 ≤ q r) (hg : ∀ r ∈ Icc 0 T, g r ≤ ENNReal.ofReal m)
    (hσ : ∀ r ∈ Ioo 0 T, 0 < σ r ∧ σ r < S / 1000) (h₁ : t₁ ∈ Icc 0 T) (h₂ : t₂ ∈ Icc 0 T)
    (h1 : Q t₂ ≤ Q t₁ + C * ∫⁻ r in Ioo (min t₁ t₂) (max t₁ t₂),
      (g r + ENNReal.ofReal (1 + r)) * ENNReal.ofReal (Real.log (S / σ r)) *
        (ENNReal.ofReal (σ r) + Q r))
    (hψi : IntegrableOn ψ (Ioo (min t₁ t₂) (max t₁ t₂)))
    (hψ : ∀ r ∈ Ioo (min t₁ t₂) (max t₁ t₂), 0 ≤ ψ r ∧
      (m + 1 + r) * Real.log (S / σ r) * (σ r + q r) ≤ ψ r) :
    q t₂ ≤ q t₁ + C * ∫ r in Ioo (min t₁ t₂) (max t₁ t₂), ψ r := by
  set I := Ioo (min t₁ t₂) (max t₁ t₂) with hI
  have hIT : I ⊆ Ioo 0 T := Ioo_subset_Ioo (le_min h₁.1 h₂.1) (max_le h₁.2 h₂.2)
  have h2 : (∫⁻ r in I, (g r + ENNReal.ofReal (1 + r)) * ENNReal.ofReal (Real.log (S / σ r)) *
        (ENNReal.ofReal (σ r) + Q r)) ≤ ENNReal.ofReal (∫ r in I, ψ r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hψi]
    swap
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact (hψ r hr).1
    refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun r hr => ?_)
    have hrT := hIT hr
    have hr' := Ioo_subset_Icc_self hrT
    obtain ⟨hσ0, hσS⟩ := hσ r hrT
    have hL : 0 ≤ Real.log (S / σ r) :=
      Real.log_nonneg ((one_le_div hσ0).2 (by linarith only [hσS, hS]))
    have hr1 : 0 ≤ 1 + r := by linarith only [hrT.1]
    have hm1 : 0 ≤ m + 1 + r := by linarith only [hm, hr1]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hψ r hr).2)
    rw [hQq r hr', ENNReal.ofReal_mul (mul_nonneg hm1 hL), ENNReal.ofReal_mul hm1,
      ENNReal.ofReal_add hσ0.le (hq0 r)]
    refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
    refine (add_le_add (hg r hr') le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_add hm hr1]
    exact congrArg _ (by ring)
  have h3 := h1.trans (add_le_add le_rfl (mul_le_mul' le_rfl h2))
  have hi0 : 0 ≤ ∫ r in I, ψ r :=
    setIntegral_nonneg measurableSet_Ioo fun r hr => (hψ r hr).1
  rw [hQq t₂ h₂, hQq t₁ h₁, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
    ← ENNReal.ofReal_add (hq0 _) (mul_nonneg (NNReal.coe_nonneg C) hi0)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (hq0 _) (mul_nonneg (NNReal.coe_nonneg C) hi0))).1 h3

/-- With the constant cut-off `σ = S/2000`, the inequality shows that a bounded `q` is Lipschitz. -/
private lemma main_continuous {q : ℝ → ℝ} {C : ℝ≥0} {S T m B : ℝ} (hS : 0 < S) (hT : 0 < T)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hq0 : ∀ r, 0 ≤ q r) (hqB : ∀ r ∈ Icc 0 T, q r ≤ B)
    (h : MainIneq q C S T m) : ContinuousOn q (Icc 0 T) := by
  set K : ℝ := (m + 1 + T) * Real.log 2000 * (S / 2000 + B) with hK
  have hlog : 0 ≤ Real.log 2000 := Real.log_nonneg (by norm_num)
  have hmT : 0 ≤ m + 1 + T := by linarith only [hm, hT]
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hmT hlog) (add_nonneg (by positivity) hB)
  have hσ : ∀ r ∈ Ioo 0 T, 0 < S / 2000 ∧ S / 2000 < S / 1000 := fun _ _ =>
    ⟨by positivity, by linarith only [hS]⟩
  have h1 : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, q t₂ ≤ q t₁ + C * K * |t₂ - t₁| := by
    intro t₁ h₁ t₂ h₂
    have h2 := h (fun _ => S / 2000) (fun _ => K) hσ t₁ h₁ t₂ h₂
      (integrableOn_const measure_Ioo_lt_top.ne) fun r hr => by
        refine ⟨hK0, ?_⟩
        have hrT : r ∈ Ioo 0 T :=
          Ioo_subset_Ioo (le_min h₁.1 h₂.1) (max_le h₁.2 h₂.2) hr
        have e1 : S / (S / 2000) = 2000 := by
          field_simp
        rw [e1, hK]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hrT.2]) hlog)
          (add_le_add le_rfl (hqB r (Ioo_subset_Icc_self hrT)))
          (add_nonneg (by positivity) (hq0 r)) (mul_nonneg hmT hlog)
    rw [setIntegral_const, Real.volume_real_Ioo_of_le min_le_max, max_sub_min_eq_abs,
      smul_eq_mul] at h2
    exact h2.trans_eq (by ring)
  refine (LipschitzOnWith.of_dist_le_mul (K := (C * K).toNNReal) fun a ha b hb => ?_).continuousOn
  rw [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg C) hK0), Real.dist_eq, Real.dist_eq,
    abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith only [h1 b hb a ha]
  · have := h1 a ha b hb
    rw [abs_sub_comm b a] at this
    linarith only [this]

/-- With the cut-off `σ = S min(f, 1/2000)` and `x ≤ f ≤ e⁻¹`, the right-hand side is bounded by
`8 (S+1) (m+1) (1+r) f log(1/f)`. -/
private lemma main_pointwise {S m r f x : ℝ} (hS : 0 < S) (hm : 0 ≤ m) (hr : 0 < r) (hf : 0 < f)
    (hfe : f ≤ Real.exp (-1)) (hx0 : 0 ≤ x) (hxf : x ≤ f) :
    0 ≤ 8 * (S + 1) * (m + 1) * (1 + r) * (Real.log (1 / f) * f) ∧
      (m + 1 + r) * Real.log (S / (S * min f (1 / 2000))) * (S * min f (1 / 2000) + x) ≤
        8 * (S + 1) * (m + 1) * (1 + r) * (Real.log (1 / f) * f) := by
  have hL1 : 1 ≤ Real.log (1 / f) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hf hfe
    rw [Real.log_exp] at this
    linarith only [this]
  have hr1 : 0 ≤ 1 + r := by linarith only [hr]
  have hσ0 : 0 < S * min f (1 / 2000) := mul_pos hS (lt_min hf (by norm_num))
  have hσf : S * min f (1 / 2000) ≤ S * f := mul_le_mul_of_nonneg_left (min_le_left _ _) hS.le
  have hσS : S * min f (1 / 2000) ≤ S := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hS.le).trans ?_
    linarith only [hS]
  have hLσ : 0 ≤ Real.log (S / (S * min f (1 / 2000))) :=
    Real.log_nonneg ((one_le_div hσ0).2 hσS)
  have h4 : S * min f (1 / 2000) + x ≤ (S + 1) * f := by linarith only [hσf, hxf]
  have h7 : m + 1 + r ≤ (m + 1) * (1 + r) := by
    have : 0 ≤ m * r := mul_nonneg hm hr.le
    linarith only [this]
  have hm1 : 0 ≤ m + 1 := by linarith only [hm]
  have hG0 : 0 ≤ (m + 1) * (1 + r) := mul_nonneg hm1 hr1
  refine ⟨?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hS]) hm1) hr1)
      (mul_nonneg (zero_le_one.trans hL1) hf.le)
  refine (mul_le_mul (mul_le_mul h7 (main_log_cut hS hf hfe) hLσ hG0) h4
    (add_nonneg hσ0.le hx0) (mul_nonneg hG0 (by linarith only [hL1]))).trans_eq ?_
  ring

/-- As long as `f = q + ε ≤ e⁻¹`, it satisfies the logarithmic integral inequality
`f(b) ≤ f(0) + ∫₀ᵇ κ (1+r) log(1/f) f`. -/
private lemma main_short_time {q : ℝ → ℝ} {C : ℝ≥0} {S T m κ ε b : ℝ} (hS : 0 < S) (hm : 0 ≤ m)
    (hq0 : ∀ r, 0 ≤ q r) (hqc : ContinuousOn q (Icc 0 T)) (h : MainIneq q C S T m)
    (hκC : C * (8 * (S + 1) * (m + 1)) ≤ κ) (hε : 0 < ε) (hb : b ∈ Icc 0 T)
    (hfb : ∀ r ∈ Icc 0 b, q r + ε ≤ Real.exp (-1)) :
    q b + ε ≤ (q 0 + ε) +
      ∫ r in (0 : ℝ)..b, κ * (1 + r) * Real.log (1 / (q r + ε)) * (q r + ε) := by
  set f : ℝ → ℝ := fun r => q r + ε with hf
  change f b ≤ f 0 + ∫ r in (0 : ℝ)..b, κ * (1 + r) * Real.log (1 / f r) * f r
  have hfpos : ∀ r, 0 < f r := fun r => add_pos_of_nonneg_of_pos (hq0 r) hε
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 (hb.1.trans hb.2)
  set σ : ℝ → ℝ := fun r => S * min (f r) (1 / 2000) with hσd
  have hσ : ∀ r ∈ Ioo 0 T, 0 < σ r ∧ σ r < S / 1000 := by
    intro r _
    refine ⟨mul_pos hS (lt_min (hfpos r) (by norm_num)), ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hS.le).trans_lt ?_
    linarith only [hS]
  set ψ : ℝ → ℝ := fun r => 8 * (S + 1) * (m + 1) * (1 + r) * (Real.log (1 / f r) * f r) with hψ
  have hfc : ContinuousOn f (Icc 0 b) :=
    (hqc.mono (Icc_subset_Icc_right hb.2)).add continuousOn_const
  have hlog : ContinuousOn (fun r => Real.log (1 / f r)) (Icc 0 b) :=
    (continuousOn_const.div hfc fun r _ => (hfpos r).ne').log
      fun r _ => (one_div_pos.2 (hfpos r)).ne'
  have hψc : ContinuousOn ψ (Icc 0 b) :=
    (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).mul (hlog.mul hfc)
  have hkc : ContinuousOn (fun r => κ * (1 + r) * Real.log (1 / f r) * f r) (Icc 0 b) := by
    have hk : Continuous fun r : ℝ => κ * (1 + r) := by fun_prop
    exact (hk.continuousOn.mul hlog).mul hfc
  have hmm : Ioo (min (0 : ℝ) b) (max 0 b) = Ioo 0 b := by
    rw [min_eq_left hb.1, max_eq_right hb.1]
  -- the integral inequality with the cut-off `σ` and the majorant `ψ`
  have h3 := h σ ψ hσ 0 h0 b hb
    (by rw [hmm]; exact hψc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (fun r hr => by
      rw [hmm] at hr
      exact main_pointwise hS hm hr.1 (hfpos r) (hfb r (Ioo_subset_Icc_self hr)) (hq0 r)
        (le_add_of_nonneg_right hε.le))
  rw [hmm] at h3
  -- the constant `C` is absorbed in `κ`
  have h4 : (C : ℝ) * (∫ r in Ioo 0 b, ψ r) ≤
      ∫ r in (0 : ℝ)..b, κ * (1 + r) * Real.log (1 / f r) * f r := by
    rw [intervalIntegral.integral_of_le hb.1, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_mono_on
      ((hψc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _)
      (hkc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun r hr => ?_
    have hfr := hfb r (Ioo_subset_Icc_self hr)
    have hL0 : 0 ≤ Real.log (1 / f r) :=
      Real.log_nonneg ((one_le_div (hfpos r)).2
        (hfr.trans (Real.exp_le_one_iff.2 (by norm_num))))
    have hr1 : 0 ≤ 1 + r := by linarith only [hr.1]
    have e1 : (C : ℝ) * ψ r = (C * (8 * (S + 1) * (m + 1))) * (1 + r) *
        (Real.log (1 / f r) * f r) := by
      simp only [hψ]; ring
    have e2 : κ * (1 + r) * Real.log (1 / f r) * f r =
        κ * (1 + r) * (Real.log (1 / f r) * f r) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκC hr1)
      (mul_nonneg hL0 (hfpos r).le)
  change q b + ε ≤ (q 0 + ε) + _
  linarith only [h3, h4]

/-- The logarithmic Gronwall argument: up to the horizon, `q(t) ≤ q(0)^{exp(-κ ⟨t⟩²)}`.
It is applied to `q + ε`, and then `ε → 0`. -/
private lemma main_log_gronwall {q : ℝ → ℝ} {C : ℝ≥0} {S T m κ d : ℝ} (hS : 0 < S) (hT : 0 < T)
    (hm : 0 ≤ m) (hκ : 0 < κ) (hκC : C * (8 * (S + 1) * (m + 1)) ≤ κ) (hq0 : ∀ r, 0 ≤ q r)
    (hqc : ContinuousOn q (Icc 0 T)) (h : MainIneq q C S T m) (hd : 0 ≤ d)
    (hd2 : d ^ 2 ≤ 1 / 9000) (hq00 : q 0 = d ^ 2) (hTd : 0 < d → T ≤ mainHorizon κ d) :
    ∀ t ∈ Icc 0 T, q t ≤ (d ^ 2) ^ Real.exp (-(κ * (1 + t ^ 2))) := by
  intro t ht
  set k : ℝ → ℝ := fun r => κ * (1 + r) with hk
  have hkint : ∀ b : ℝ, (∫ r in (0 : ℝ)..b, k r) = κ * (b + b ^ 2 / 2) := by
    intro b
    rw [hk, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp only [sub_zero, smul_eq_mul, mul_one]
    ring
  set E : ℝ := Real.exp (-(κ * (1 + t ^ 2))) with hE
  have main : ∀ᶠ ε in 𝓝[>] (0 : ℝ), q t ≤ (d ^ 2 + ε) ^ E := by
    filter_upwards [main_eventually_small hκ hT hd hd2 hTd, self_mem_nhdsWithin]
      with ε ⟨h1, h2⟩ (hε : 0 < ε)
    rw [← hkint] at h2
    set f : ℝ → ℝ := fun r => q r + ε with hf
    have hfpos : ∀ r, 0 < f r := fun r => add_pos_of_nonneg_of_pos (hq0 r) hε
    have hf00 : f 0 = d ^ 2 + ε := by simp only [hf, hq00]
    have hfc : ContinuousOn f (Icc 0 T) := hqc.add continuousOn_const
    have hgron := nonlinear_gronwall_local (k := k) hT.le hfc
      (fun r _ => (hfpos r).le) (fun r hr => mul_nonneg hκ.le (by linarith only [hr.1]))
      (Continuous.intervalIntegrable (by rw [hk]; fun_prop) _ _)
      (fun b hb hfb => main_short_time hS hm hq0 hqc h hκC hε hb hfb)
      (hf00 ▸ h1) (fun _ => hf00 ▸ h2) t ht
    have h3 : f 0 ^ Real.exp (-∫ r in (0 : ℝ)..t, k r) ≤ (d ^ 2 + ε) ^ E := by
      rw [hf00]
      refine Real.rpow_le_rpow_of_exponent_ge (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)
        (h1.le.trans (Real.exp_le_one_iff.2 (by norm_num))) ?_
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [hkint]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (t - 1), ht.1]) hκ.le
    exact (le_add_of_nonneg_right hε.le).trans (hgron.trans h3)
  -- the limit `ε → 0`
  have hpos : Tendsto (fun ε : ℝ => d ^ 2 + ε) (𝓝[>] 0) (𝓝 (d ^ 2)) := by
    have : Tendsto (fun ε : ℝ => d ^ 2 + ε) (𝓝 0) (𝓝 (d ^ 2 + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hE0 : 0 < E := Real.exp_pos _
  exact ge_of_tendsto (((Real.continuousAt_rpow_const _ E (Or.inr hE0.le)).tendsto).comp hpos) main

/-- Taking square roots: `y ≤ (d²)^E` gives `y^{1/2} ≤ d^E`, in `ℝ≥0∞`. -/
private lemma main_sqrt {x : ℝ≥0∞} {y d E : ℝ} (hx : x = ENNReal.ofReal y) (hd : 0 ≤ d)
    (h : y ≤ (d ^ 2) ^ E) : x ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (d ^ E) := by
  have e3 : (d ^ 2) ^ E = (d ^ E) ^ 2 := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd, mul_comm, Real.rpow_mul hd,
      Real.rpow_natCast]
  have h5 : x ≤ ENNReal.ofReal (d ^ E) ^ 2 := by
    rw [hx, ← ENNReal.ofReal_pow (Real.rpow_nonneg hd _), ← e3]
    exact ENNReal.ofReal_le_ofReal h
  refine (ENNReal.rpow_le_rpow h5 (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

/-- **Theorem 10.1** (`thm:weak-cty`), very weak Hölder continuity of the data-to-solution map. With
`d(t) = dist_{𝓔⁰([0, S])}(t)`, the conclusion is `d(t) ≤ d(0)^{exp(-κ ⟨t⟩²)}`. For `d(0) = 0`
there is no restriction on `T`. -/
theorem weak_continuity {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {N M : ℕ} (hM : 1 ≤ M)
    (hMN : M ≤ N) (hN : 2 ≤ N) (Γ : ℝ) : ∃ (κ : ℝ) (Ts : ℝ → ℝ), 0 < κ ∧
    (∀ d, 0 < d → d ^ 2 ≤ 1 / 9000 → 0 < Ts d) ∧ Tendsto Ts (𝓝[>] 0) atTop ∧
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig),
    0 < T →
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal Γ →
    eLpNorm (X' 0 0).G ⊤ volume ≤ ENNReal.ofReal Γ →
    ∀ d₀ : ℝ, 0 ≤ d₀ → d₀ ^ 2 ≤ 1 / 9000 →
    sqDistE0 N M S X X' A A' φ φ' 0 = ENNReal.ofReal (d₀ ^ 2) → (0 < d₀ → T ≤ Ts d₀) →
    ∀ t ∈ Icc 0 T, sqDistE0 N M S X X' A A' φ φ' t ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (d₀ ^ Real.exp (-(κ * (1 + t ^ 2)))) := by
  obtain ⟨C, hC⟩ := sqDistE0_ineq hlam hS hM hMN hN
  -- the constants: `m` bounds the Gauss tension fields, `κ` absorbs the constant `C`
  set m : ℝ := 2 * max Γ 0 with hmdef
  have hm : 0 ≤ m := by linarith only [hmdef, le_max_right Γ 0]
  set κ : ℝ := C * (8 * (S + 1) * (m + 1)) + 1 with hκ
  have hκ0 : 0 < κ := by
    have : 0 ≤ (C : ℝ) * (8 * (S + 1) * (m + 1)) :=
      mul_nonneg (NNReal.coe_nonneg C)
        (mul_nonneg (by linarith only [hS]) (by linarith only [hm]))
    rw [hκ]; linarith only [this]
  -- Step 1: the time horizon
  refine ⟨κ, mainHorizon κ, hκ0, fun d hd hd2 => main_horizon_pos hκ0 hd hd2,
    main_horizon_tendsto hκ0, ?_⟩
  intro T A A' φ φ' X X' hT h h' hA hA' hd hd' hg hg' d₀ hd₀ hd₀2 hQ0 hTd t ht
  set Q : ℝ → ℝ≥0∞ := fun t => sqDistE0 N M S X X' A A' φ φ' t with hQ
  obtain ⟨CQ, hCQ⟩ := exists_sqDistE0_le hlam hT hS N M h h'
  set q : ℝ → ℝ := fun r => (Q r).toReal with hq
  have hq0 : ∀ r, 0 ≤ q r := fun r => ENNReal.toReal_nonneg
  have hQq : ∀ r ∈ Icc 0 T, Q r = ENNReal.ofReal (q r) := fun r hr =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hCQ r hr))).symm
  -- Step 2: the Gauss tension field is bounded
  have hgauss : ∀ r ∈ Icc 0 T, eLpNorm (X r 0).G ⊤ volume + eLpNorm (X' r 0).G ⊤ volume ≤
      ENNReal.ofReal m := by
    intro r hr
    have hΓ : ENNReal.ofReal Γ ≤ ENNReal.ofReal (max Γ 0) :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    rw [eLpNorm_congr_ae (h.G_ae_eq hT hS hr), eLpNorm_congr_ae (h'.G_ae_eq hT hS hr), hmdef,
      two_mul, ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    exact add_le_add (hg.trans hΓ) (hg'.trans hΓ)
  -- Step 3: the integral inequality for the real function `q`
  have step : MainIneq q C S T m := fun σ ψ hσ t₁ h₁ t₂ h₂ hψi hψ =>
    main_real_ineq hS hm hQq hq0 hgauss hσ h₁ h₂
      (hC T A A' φ φ' X X' σ hT h h' hA hA' hd hd' hσ t₁ h₁ t₂ h₂) hψi hψ
  -- Step 4: `q` is continuous
  have hqc : ContinuousOn q (Icc 0 T) := by
    refine main_continuous hS hT hm CQ.2 hq0 (fun r hr => ?_) step
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hCQ r hr)
  have hq00 : q 0 = d₀ ^ 2 := by
    simp only [hq, hQ]
    rw [hQ0, ENNReal.toReal_ofReal (sq_nonneg _)]
  -- Step 5: the logarithmic Gronwall inequality
  have hfin := main_log_gronwall hS hT hm hκ0 (le_add_of_nonneg_right zero_le_one) hq0 hqc step
    hd₀ hd₀2 hq00 hTd t ht
  -- Step 6: take square roots
  exact main_sqrt (hQq t ht) hd₀ hfin

end Magnetic
