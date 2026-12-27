module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Parabolic.MaxPrincipleCore

/-!
# The parabolic maximum principle

A smooth `Φ` of at most exponential growth with `L¹_loc` trace `Φ₀` satisfies, pointwise,
`‖Φ(s)‖ ≤ e^{sΔ}‖Φ₀‖ + ∫₀^s e^{(s-s')Δ}‖(𝐃_s - 𝐃^ℓ𝐃_ℓ)Φ(s')‖ ds'`.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace Magnetic

open Heat

/-- The heat kernel concentrates at the origin as `t → 0⁺`. -/
private lemma le_setIntegral_heatKernel_ball {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : Plane) :
    1 - 2 * Real.exp (-r ^ 2 / (8 * t)) ≤ ∫ y in ball x r, heatKernel t (x - y) := by
  have ht2 : 0 < 2 * t := by positivity
  have h1 := integral_add_compl (measurableSet_ball (x := x) (ε := r))
    (integrable_heatKernel_sub ht x)
  rw [integral_heatKernel_sub ht x] at h1
  have h2 : ∫ y in (ball x r)ᶜ, heatKernel t (x - y) ≤ 2 * Real.exp (-r ^ 2 / (8 * t)) := by
    set c := 2 * Real.exp (-r ^ 2 / (8 * t)) with hc
    have hi : Integrable fun y => c * heatKernel (2 * t) (x - y) :=
      (integrable_heatKernel_sub ht2 x).const_mul c
    calc ∫ y in (ball x r)ᶜ, heatKernel t (x - y)
        ≤ ∫ y in (ball x r)ᶜ, c * heatKernel (2 * t) (x - y) := by
          refine setIntegral_mono_on (integrable_heatKernel_sub ht x).integrableOn hi.integrableOn
            measurableSet_ball.compl fun y hy => ?_
          have hy' : r ≤ ‖x - y‖ := by
            rw [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
            exact hy
          have hsplit : heatKernel t (x - y) =
              2 * Real.exp (-(‖x - y‖ ^ 2) / (8 * t)) * heatKernel (2 * t) (x - y) := by
            rw [heatKernel_two_mul, heatKernel,
              show -(‖x - y‖ ^ 2) / (4 * t) =
                -(‖x - y‖ ^ 2) / (8 * t) + -(‖x - y‖ ^ 2) / (8 * t) by ring, Real.exp_add]
            field_simp
            ring
          rw [hsplit, hc]
          refine mul_le_mul_of_nonneg_right ?_ (heatKernel_nonneg ht2.le _)
          gcongr
      _ ≤ ∫ y, c * heatKernel (2 * t) (x - y) :=
          setIntegral_le_integral hi (ae_of_all _ fun y =>
            mul_nonneg (by positivity) (heatKernel_nonneg ht2.le _))
      _ = c := by rw [integral_const_mul, integral_heatKernel_sub ht2, mul_one]
  linarith

/-- The maximum principle at any `s ∈ (0, S]` where `Φ` is continuous from within the slab. -/
private lemma maximum_principle_core {S s : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {Φ : HPlane → ℂ}
    {Φ₀ : Plane → ℂ} (hA : ContDiffOn ℝ 1 A (slab S)) (hΦ : ContDiffOn ℝ 2 Φ (slab S))
    (hgrowth : ExpGrowth S Φ) (hΦ₀ : HasTrace 1 Φ Φ₀) (hs : 0 < s) (hsS : s ≤ S) (x : Plane)
    (hcont : ContinuousWithinAt Φ (slab S) (s, x)) :
    ‖Φ (s, x)‖ₑ ≤ heatL s (fun y => ‖Φ₀ y‖ₑ) x +
      ∫⁻ s' in Ioo 0 s, heatL (s - s') (fun y => ‖parOp A Φ (s', y)‖ₑ) x := by
  set H := heatL s (fun y => ‖Φ₀ y‖ₑ) x with hH
  set K := ∫⁻ s' in Ioo 0 s, heatL (s - s') (fun y => ‖parOp A Φ (s', y)‖ₑ) x with hK
  by_cases htop : H + K = ⊤
  · rw [htop]; exact le_top
  have hKtop : K ≠ ⊤ := (ENNReal.add_ne_top.1 htop).2
  obtain ⟨χ, C, hC0, hχ⟩ := exists_spaceCutoff
  have hΦc : ContinuousOn Φ (slab S) := hΦ.continuousOn
  -- a bound for the localised average on small balls, uniform in `b < s`
  have hball : ∀ b ∈ Ioo 0 s, ∀ r : ℝ, 0 < r →
      ∫⁻ y in ball x r, ENNReal.ofReal (heatKernel (s - b) (x - y) * ‖Φ (b, y)‖) ≤ H + K := by
    intro b hb r hr
    set T := (b + s) / 2 with hT
    have hbT : b < T := by rw [hT]; linarith [hb.2]
    have hTs : T < s := by rw [hT]; linarith [hb.2]
    obtain ⟨D, hD0, hD⟩ := exists_heatTestErr_bound hsS hTs hgrowth hΦc x
    have hn : ∀ n : ℕ, ENNReal.ofReal (heatAvg s x (χ n) Φ b) ≤
        H + (K + ENNReal.ofReal (D * (C / ((n : ℝ) + 1)))) := by
      intro n
      obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := hχ n
      obtain ⟨g, hg, hgb, hgi⟩ := hD (χ n) (C / ((n : ℝ) + 1)) (by positivity) h6 h7
      have hmono : ∀ a ∈ Ioo 0 b, heatAvg s x (χ n) Φ b ≤
          heatAvg s x (χ n) Φ a + (K.toReal + D * (C / ((n : ℝ) + 1))) := by
        intro a ha
        refine le_add_of_forall_testFn (T := T)
          ((continuousOn_heatAvg hsS h1.continuous h2 hΦc).mono (Ioo_subset_Ioo_right hTs.le))
          (fun θ hθ hθc hθs hθ0 hθ1 => ?_) ha.1 ha.2 hbT
        refine (integral_neg_deriv_mul_heatAvg_le hsS hTs hA hΦ h1 h2 h3 h4 hθ hθc hθs hθ0 hθ1
          hKtop hg hgb).trans ?_
        rw [← hK]
        gcongr
      have hE0 : 0 ≤ D * (C / ((n : ℝ) + 1)) := by positivity
      refine le_of_frequently_le_heatAvg hs hsS h1.continuous h2 h3 h4 hΦc hΦ₀ ?_
      filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
      refine (ENNReal.ofReal_le_ofReal (hmono a ha)).trans (ENNReal.ofReal_add_le.trans ?_)
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hE0, ENNReal.ofReal_toReal hKtop]
    have hlim : Tendsto (fun n : ℕ => H + (K + ENNReal.ofReal (D * (C / ((n : ℝ) + 1))))) atTop
        (𝓝 (H + K)) := by
      have h0 : Tendsto (fun n : ℕ => D * (C / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (D * C)
        rw [mul_zero] at this
        refine this.congr fun n => by ring
      have h1 := ENNReal.tendsto_ofReal h0
      rw [ENNReal.ofReal_zero] at h1
      have h2 := (tendsto_const_nhds (x := H)).add ((tendsto_const_nhds (x := K)).add h1)
      rwa [add_zero] at h2
    refine ge_of_tendsto hlim ?_
    have hev : ∀ᶠ n : ℕ in atTop, ‖x‖ + r ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [hev] with n hnr
    refine le_trans ?_ (hn n)
    obtain ⟨h1, h2, h3, -, h5, -, -⟩ := hχ n
    have hsb : 0 < s - b := sub_pos.2 hb.2
    have hbS : b ∈ Ioo 0 S := ⟨hb.1, hb.2.trans_le hsS⟩
    have hcb : Continuous fun y => Φ (b, y) :=
      hΦc.comp_continuous (by fun_prop) fun y => ⟨hbS, mem_univ _⟩
    have hint : Integrable fun y => heatKernel (s - b) (x - y) * χ n y * ‖Φ (b, y)‖ := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (((continuous_heatKernel _).comp (continuous_const.sub continuous_id)).mul
          h1.continuous).mul hcb.norm
      · exact (h2.mul_left).mul_right
    have hnn : ∀ y, 0 ≤ heatKernel (s - b) (x - y) * χ n y * ‖Φ (b, y)‖ := fun y =>
      mul_nonneg (mul_nonneg (heatKernel_nonneg hsb.le _) (h3 y)) (norm_nonneg _)
    rw [heatAvg, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (ball x r) _)
    refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have hy1 : χ n y = 1 := by
      refine h5 y ?_
      rw [mem_ball, dist_eq_norm] at hy
      have := norm_le_norm_add_norm_sub' y x
      linarith
    simp only [hy1, mul_one]
  -- let `b → s` on a small ball
  have hfin : ‖Φ (s, x)‖ ≤ (H + K).toReal := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ z in 𝓝[slab S] (s, x), ‖Φ (s, x)‖ - ε < ‖Φ z‖ :=
      hcont.norm.eventually_const_lt (by linarith)
    obtain ⟨r, hr, hΦr⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have hlim : Tendsto (fun b => (‖Φ (s, x)‖ - ε) * (1 - 2 * Real.exp (-r ^ 2 / (8 * (s - b)))))
        (𝓝[<] s) (𝓝 (‖Φ (s, x)‖ - ε)) := by
      have h0 : Tendsto (fun b : ℝ => 8 * (s - b)) (𝓝[<] s) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun b : ℝ => 8 * (s - b) := by fun_prop
          have h := this.tendsto s
          rw [sub_self, mul_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with b hb
          exact mul_pos (by norm_num) (sub_pos.2 hb)
      have h1 : Tendsto (fun b : ℝ => -r ^ 2 / (8 * (s - b))) (𝓝[<] s) atBot := by
        have h := (tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop_of_neg
          (show -r ^ 2 < 0 by have := pow_pos hr 2; linarith)
        exact h.congr fun b => by simp [div_eq_mul_inv]
      have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul 2).const_sub 1
      rw [mul_zero, sub_zero] at h2
      have h3 := h2.const_mul (‖Φ (s, x)‖ - ε)
      rwa [mul_one] at h3
    have : ‖Φ (s, x)‖ - ε ≤ (H + K).toReal := by
      rcases le_or_gt (‖Φ (s, x)‖ - ε) 0 with h0 | h0
      · exact h0.trans ENNReal.toReal_nonneg
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (show max 0 (s - r) < s from max_lt hs (by linarith))]
        with b hb
      have hb0 : 0 < b := (le_max_left _ _).trans_lt hb.1
      have hbr : s - r < b := (le_max_right _ _).trans_lt hb.1
      have hsb : 0 < s - b := sub_pos.2 hb.2
      have h1 := hball b ⟨hb0, hb.2⟩ r hr
      have hGi : IntegrableOn (fun y => (‖Φ (s, x)‖ - ε) * heatKernel (s - b) (x - y))
          (ball x r) := ((integrable_heatKernel_sub hsb x).const_mul _).integrableOn
      have h2 : ENNReal.ofReal
          (∫ y in ball x r, (‖Φ (s, x)‖ - ε) * heatKernel (s - b) (x - y)) ≤ H + K := by
        rw [ofReal_integral_eq_lintegral_ofReal hGi
          (ae_of_all _ fun y => mul_nonneg h0.le (heatKernel_nonneg hsb.le _))]
        refine le_trans (lintegral_mono_ae ?_) h1
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left (le_of_lt ?_) (heatKernel_nonneg hsb.le _)
        refine @hΦr (b, y) ⟨?_, ⟨hb0, hb.2.trans_le hsS⟩, mem_univ _⟩
        rw [mem_ball, Prod.dist_eq]
        refine max_lt ?_ (mem_ball.1 hy)
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hb.2], by linarith⟩
      rw [ENNReal.ofReal_le_iff_le_toReal htop, integral_const_mul] at h2
      exact (mul_le_mul_of_nonneg_left (le_setIntegral_heatKernel_ball hsb hr x) h0.le).trans h2
    linarith
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hfin).trans ENNReal.ofReal_toReal_le

/-- **Parabolic maximum principle** (paper, the lemma on the parabolic maximum principle):
`‖Φ(s, x)‖ ≤ e^{sΔ}‖Φ₀‖(x) + ∫₀^s e^{(s-s')Δ}‖(𝐃_s - 𝐃^ℓ𝐃_ℓ)Φ(s')‖(x) ds'`. -/
theorem parabolic_maximum_principle {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {Φ : HPlane → ℂ}
    {Φ₀ : Plane → ℂ} (hA : ContDiffOn ℝ 1 A (slab S)) (hΦ : ContDiffOn ℝ 2 Φ (slab S))
    (hgrowth : ExpGrowth S Φ) (hΦ₀ : HasTrace 1 Φ Φ₀) {s : ℝ} (hs : s ∈ Ioo 0 S) (x : Plane) :
    ‖Φ (s, x)‖ₑ ≤ heatL s (fun y => ‖Φ₀ y‖ₑ) x +
      ∫⁻ s' in Ioo 0 s, heatL (s - s') (fun y => ‖parOp A Φ (s', y)‖ₑ) x :=
  maximum_principle_core hA hΦ hgrowth hΦ₀ hs.1 hs.2.le x
    (hΦ.continuousOn (s, x) ⟨hs, mem_univ _⟩)

/-- **Parabolic maximum principle** at the closed endpoint `s = S`, when `Φ` is continuous there
from within the slab. -/
theorem parabolic_maximum_principle_endpoint {S : ℝ} (hS : 0 < S) {A : HPlane → HPlane →L[ℝ] ℝ}
    {Φ : HPlane → ℂ} {Φ₀ : Plane → ℂ} (hA : ContDiffOn ℝ 1 A (slab S))
    (hΦ : ContDiffOn ℝ 2 Φ (slab S)) (hgrowth : ExpGrowth S Φ) (hΦ₀ : HasTrace 1 Φ Φ₀) (x : Plane)
    (hx : ContinuousWithinAt Φ (slab S) (S, x)) :
    ‖Φ (S, x)‖ₑ ≤ heatL S (fun y => ‖Φ₀ y‖ₑ) x +
      ∫⁻ s' in Ioo 0 S, heatL (S - s') (fun y => ‖parOp A Φ (s', y)‖ₑ) x :=
  maximum_principle_core hA hΦ hgrowth hΦ₀ hS le_rfl x hx

end Magnetic
