module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The non-linear Gronwall inequality (Lemma 10.2)

If `f ≥ 0` and `f t ≤ f 0 + ∫_0^t k log(1/f) f`, then `f t ≤ f 0 ^ exp(-∫_0^t k)`.

* `nonlinear_gronwall_local`: the inequality is assumed only as long as `f ≤ e⁻¹`; the smallness
  condition on `∫_0^T k` is strict.
* `nonlinear_gronwall`: Lemma 10.2 of the paper, with the non-strict smallness condition.

With the non-strict smallness condition the local version would be false: if
`∫_0^{t₁} k = log log (1 / f 0)`, then `f t₁ = e⁻¹` is possible, and `f` may then leave the region
where the inequality is assumed although `k = 0` after `t₁`.
-/

open MeasureTheory Set Filter Topology

public section

namespace Magnetic

/-- `x ↦ -x log x` is increasing on `[0, e⁻¹]`. -/
private lemma gron_negMulLog_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ Real.exp (-1)) : Real.negMulLog x ≤ Real.negMulLog y := by
  rcases hx.eq_or_lt with rfl | hx0
  · rw [Real.negMulLog_zero]
    exact Real.negMulLog_nonneg hxy (hy.trans (Real.exp_le_one_iff.2 (by norm_num)))
  have hy0 : 0 < y := hx0.trans_le hxy
  have hly : Real.log y ≤ -1 := (Real.log_le_iff_le_exp hy0).2 hy
  have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have h2 : x * Real.log (y / x) ≤ y - x := by
    calc x * Real.log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h1 hx
      _ = y - x := by field_simp
  rw [Real.log_div hy0.ne' hx0.ne'] at h2
  have h3 : (y - x) * Real.log y ≤ (y - x) * (-1) :=
    mul_le_mul_of_nonneg_left hly (sub_nonneg.2 hxy)
  simp only [Real.negMulLog]
  nlinarith only [h2, h3]

/-- The comparison function `a ^ exp(-K)` stays below `e⁻¹` as long as `K < log log (1 / a)`. -/
private lemma gron_rpow_lt {a K : ℝ} (ha : 0 < a) (ha1 : a < Real.exp (-1))
    (hK : K < Real.log (Real.log (1 / a))) : a ^ Real.exp (-K) < Real.exp (-1) := by
  have hla : Real.log a < -1 := (Real.log_lt_iff_lt_exp ha).2 ha1
  rw [one_div, Real.log_inv] at hK
  have hw : 0 < -Real.log a := by linarith only [hla]
  have h1 : Real.exp K < -Real.log a := (Real.lt_log_iff_exp_lt hw).1 hK
  have h2 : 1 < -Real.log a * Real.exp (-K) := by
    have := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-K))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  rw [Real.rpow_def_of_pos ha]
  exact Real.exp_lt_exp.2 (by linarith only [h2])

/-- The comparison for an increasing function `I ≤ e⁻¹` with
`I s - I r ≤ (-I s log (I s)) (K s - K r)`. -/
private lemma gron_core {t a : ℝ} (ht : 0 ≤ t) {I K : ℝ → ℝ} (hI : ContinuousOn I (Icc 0 t))
    (hI0 : I 0 = a) (ha : 0 < a) (hmono : MonotoneOn I (Icc 0 t))
    (hle : ∀ r ∈ Icc 0 t, I r ≤ Real.exp (-1)) (hK0 : K 0 = 0) (hKm : MonotoneOn K (Icc 0 t))
    (h : ∀ r ∈ Icc 0 t, ∀ s ∈ Icc 0 t, r ≤ s →
      I s - I r ≤ Real.negMulLog (I s) * (K s - K r)) :
    I t ≤ a ^ Real.exp (-K t) := by
  have h00 : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.2 ht
  have htt : t ∈ Icc 0 t := right_mem_Icc.2 ht
  have hpos : ∀ r ∈ Icc 0 t, 0 < I r := fun r hr =>
    ha.trans_le (hI0 ▸ hmono h00 hr hr.1)
  set w : ℝ → ℝ := fun r => -Real.log (I r) with hw
  have hw1 : ∀ r ∈ Icc 0 t, 1 ≤ w r := by
    intro r hr
    have := (Real.log_le_iff_le_exp (hpos r hr)).2 (hle r hr)
    simp only [hw]
    linarith only [this]
  have hwc : ContinuousOn w (Icc 0 t) := (hI.log fun r hr => (hpos r hr).ne').neg
  have key : ∀ η > 0, Real.log (w 0) ≤ Real.log (w t) + (1 + η) * K t := by
    intro η hη
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hwc) η hη
    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    have hn0 : (0 : ℝ) < n := (div_nonneg ht hδ.le).trans_lt hn
    set p : ℕ → ℝ := fun i => t * (i / n) with hp
    have hpm : ∀ i ≤ n, p i ∈ Icc 0 t := by
      intro i hi
      have h1 : (i : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hi)
      exact ⟨mul_nonneg ht (by positivity), mul_le_of_le_one_right ht h1⟩
    have step : ∀ i < n, Real.log (w (p i)) + (1 + η) * K (p i) ≤
        Real.log (w (p (i + 1))) + (1 + η) * K (p (i + 1)) := by
      intro i hi
      have hr := hpm i hi.le
      have hs := hpm (i + 1) hi
      set r := p i with hr'
      set s := p (i + 1) with hs'
      have hrs : r ≤ s := by
        refine mul_le_mul_of_nonneg_left ?_ ht
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hn0.le
      have hsr : s - r = t / n := by
        simp only [hr', hs', hp, Nat.cast_add, Nat.cast_one]
        ring
      have hdist : dist r s < δ := by
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hrs), hsr,
          div_lt_iff₀ hn0, mul_comm]
        exact (div_lt_iff₀ hδ).1 hn
      have hd := huc r hr s hs hdist
      rw [Real.dist_eq] at hd
      set d := w r - w s with hd'
      have hd0 : 0 ≤ d := by
        have := Real.log_le_log (hpos r hr) (hmono hr hs hrs)
        simp only [hd', hw]
        linarith only [this]
      have hdη : d ≤ η := (le_abs_self _).trans hd.le
      have hΔ : 0 ≤ K s - K r := sub_nonneg.2 (hKm hr hs hrs)
      have hIr : I r = I s * Real.exp (-d) := by
        have : -d = Real.log (I r) - Real.log (I s) := by
          simp only [hd', hw]
          ring
        rw [this, Real.exp_sub, Real.exp_log (hpos r hr), Real.exp_log (hpos s hs)]
        have := (hpos s hs).ne'
        field_simp
      have h1 : 1 - Real.exp (-d) ≤ w s * (K s - K r) := by
        have h2 := h r hr s hs hrs
        have h3 : Real.negMulLog (I s) = I s * w s := by
          simp only [Real.negMulLog, hw]
          ring
        rw [hIr, h3] at h2
        refine le_of_mul_le_mul_left ?_ (hpos s hs)
        linarith only [h2]
      have h4 : d ≤ (1 + d) * (w s * (K s - K r)) := by
        have h5 : Real.exp (-d) * (1 + d) ≤ 1 := by
          have h6 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (Real.exp_pos (-d)).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm d] at h6
          exact h6
        have h7 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + d by linarith only [hd0])
        nlinarith only [h5, h7]
      have hws : 0 < w s := one_pos.trans_le (hw1 s hs)
      have h8 : w r ≤ w s * Real.exp ((1 + η) * (K s - K r)) := by
        have h9 : (1 + d) * (w s * (K s - K r)) ≤ (1 + η) * (w s * (K s - K r)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hdη]) (mul_nonneg hws.le hΔ)
        have h10 := mul_le_mul_of_nonneg_left
          (Real.add_one_le_exp ((1 + η) * (K s - K r))) hws.le
        have h11 : w r = w s + d := by rw [hd']; ring
        nlinarith only [h4, h9, h10, h11]
      have h12 := Real.log_le_log (one_pos.trans_le (hw1 r hr)) h8
      rw [Real.log_mul hws.ne' (Real.exp_pos _).ne', Real.log_exp] at h12
      linarith only [h12]
    have chain : ∀ i ≤ n, Real.log (w (p 0)) + (1 + η) * K (p 0) ≤
        Real.log (w (p i)) + (1 + η) * K (p i) := by
      intro i
      induction i with
      | zero => exact fun _ => le_rfl
      | succ i ih => exact fun hi => (ih (Nat.le_of_succ_le hi)).trans (step i hi)
    have h0 : p 0 = 0 := by simp [hp]
    have h1 : p n = t := by simp [hp, hn0.ne']
    have := chain n le_rfl
    rwa [h0, h1, hK0, mul_zero, add_zero] at this
  have hlim : Real.log (w 0) ≤ Real.log (w t) + K t := by
    have hc : Tendsto (fun η : ℝ => Real.log (w t) + (1 + η) * K t) (𝓝[>] 0)
        (𝓝 (Real.log (w t) + (1 + 0) * K t)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [add_zero, one_mul] at hc
    exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun η hη => key η hη)
  have hw00 : 0 < w 0 := one_pos.trans_le (hw1 0 h00)
  have hwt : 0 < w t := one_pos.trans_le (hw1 t htt)
  have h1 : w 0 * Real.exp (-K t) ≤ w t := by
    have h2 := Real.exp_le_exp.2 (show Real.log (w 0) + -K t ≤ Real.log (w t) by
      linarith only [hlim])
    rwa [Real.exp_add, Real.exp_log hw00, Real.exp_log hwt] at h2
  have h3 : w 0 = -Real.log a := by simp only [hw, hI0]
  rw [Real.rpow_def_of_pos ha, ← Real.exp_log (hpos t htt)]
  refine Real.exp_le_exp.2 ?_
  rw [h3] at h1
  simp only [hw] at h1
  linarith only [h1]

/-- The primitive of `k` is monotone for `k ≥ 0`. -/
private lemma gron_primitive_mono {T : ℝ} {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 T)
    (hg0 : ∀ t ∈ Icc 0 T, 0 ≤ g t) :
    MonotoneOn (fun t => ∫ r in (0 : ℝ)..t, g r) (Icc 0 T) := by
  intro r hr s hs hrs
  have hT : 0 ≤ T := hr.1.trans hr.2
  have hsub : ∀ x y, x ∈ Icc 0 T → y ∈ Icc 0 T → IntervalIntegrable g volume x y :=
    fun x y hx hy => hg.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT])
      (by rwa [uIcc_of_le hT]))
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hsub 0 r h0 hr) (hsub r s hr hs)
  have h2 : 0 ≤ ∫ u in r..s, g u :=
    intervalIntegral.integral_nonneg hrs fun u hu => hg0 u ⟨hr.1.trans hu.1, hu.2.trans hs.2⟩
  change (∫ u in (0 : ℝ)..r, g u) ≤ ∫ u in (0 : ℝ)..s, g u
  linarith only [h1, h2]

/-- The comparison with `a ^ exp(-∫ k)` for `a ≥ f 0`, `a > 0`, with strict smallness. It bounds the
majorant `a + ∫_0^t k (-f log f)`, hence `f` itself. -/
private lemma gron_strict {T a : ℝ} {f k : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t) (hk0 : ∀ t ∈ Icc 0 T, 0 ≤ k t)
    (hk : IntervalIntegrable k volume 0 T)
    (h : ∀ t ∈ Icc 0 T, (∀ r ∈ Icc 0 t, f r ≤ Real.exp (-1)) →
      f t ≤ f 0 + ∫ r in (0 : ℝ)..t, k r * Real.log (1 / f r) * f r)
    (ha : 0 < a) (haf : f 0 ≤ a) (ha1 : a < Real.exp (-1))
    (hK : ∫ r in (0 : ℝ)..T, k r < Real.log (Real.log (1 / a))) :
    ∀ t ∈ Icc 0 T,
      f t ≤ a + (∫ r in (0 : ℝ)..t, k r * Real.negMulLog (f r)) ∧
      a + (∫ r in (0 : ℝ)..t, k r * Real.negMulLog (f r)) ≤
        a ^ Real.exp (-∫ r in (0 : ℝ)..t, k r) := by
  set K : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, k r with hKdef
  set I : ℝ → ℝ := fun t => a + ∫ r in (0 : ℝ)..t, k r * Real.negMulLog (f r) with hIdef
  have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  -- the statement as long as `f ≤ e⁻¹`
  have main : ∀ t ∈ Icc 0 T, (∀ r ∈ Icc 0 t, f r ≤ Real.exp (-1)) →
      f t ≤ I t ∧ I t ≤ a ^ Real.exp (-K t) := by
    intro t ht hsm
    have hT : 0 ≤ T := ht.1.trans ht.2
    have h00 : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.2 ht.1
    have hsubT : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hk' : IntervalIntegrable k volume 0 t :=
      hk.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
    have hfc : ContinuousOn (fun r => Real.negMulLog (f r)) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact Real.continuous_negMulLog.comp_continuousOn (hf.mono hsubT)
    have hkf : IntervalIntegrable (fun r => k r * Real.negMulLog (f r)) volume 0 t :=
      hk'.mul_continuousOn hfc
    have hkf0 : ∀ r ∈ Icc 0 t, 0 ≤ k r * Real.negMulLog (f r) := fun r hr =>
      mul_nonneg (hk0 r (hsubT hr))
        (Real.negMulLog_nonneg (hf0 r (hsubT hr)) ((hsm r hr).trans he1))
    have hImono : MonotoneOn I (Icc 0 t) := fun r hr s hs hrs =>
      add_le_add_right (gron_primitive_mono hkf hkf0 hr hs hrs) a
    have hIc : ContinuousOn I (Icc 0 t) := by
      have := intervalIntegral.continuousOn_primitive_interval' hkf (left_mem_uIcc)
      rw [uIcc_of_le ht.1] at this
      exact continuousOn_const.add this
    have hI0 : I 0 = a := by simp [hIdef]
    have hfI : ∀ r ∈ Icc 0 t, f r ≤ I r := by
      intro r hr
      have h1 := h r (hsubT hr) fun u hu => hsm u ⟨hu.1, hu.2.trans hr.2⟩
      have h2 : (∫ u in (0 : ℝ)..r, k u * Real.log (1 / f u) * f u) =
          ∫ u in (0 : ℝ)..r, k u * Real.negMulLog (f u) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp only [one_div, Real.log_inv, Real.negMulLog]
        ring
      rw [h2] at h1
      exact h1.trans (add_le_add_left haf _)
    have hKm : MonotoneOn K (Icc 0 t) :=
      gron_primitive_mono hk' fun r hr => hk0 r (hsubT hr)
    have core : ∀ τ ∈ Icc 0 t, I τ ≤ Real.exp (-1) → I τ ≤ a ^ Real.exp (-K τ) := by
      intro τ hτ hIτ
      have hsub : Icc 0 τ ⊆ Icc 0 t := Icc_subset_Icc_right hτ.2
      have hIle : ∀ r ∈ Icc 0 τ, I r ≤ Real.exp (-1) := fun r hr =>
        (hImono (hsub hr) hτ hr.2).trans hIτ
      refine gron_core hτ.1 (hIc.mono hsub) hI0 ha (hImono.mono hsub) hIle
        (by simp [hKdef]) (hKm.mono hsub) fun r hr s hs hrs => ?_
      have hi : ∀ x y, x ∈ Icc 0 t → y ∈ Icc 0 t → uIcc x y ⊆ uIcc 0 t := fun x y hx hy =>
        uIcc_subset_uIcc (by rwa [uIcc_of_le ht.1]) (by rwa [uIcc_of_le ht.1])
      have h1 : I s - I r = ∫ u in r..s, k u * Real.negMulLog (f u) := by
        have := intervalIntegral.integral_add_adjacent_intervals
          (hkf.mono_set (hi 0 r h00 (hsub hr))) (hkf.mono_set (hi r s (hsub hr) (hsub hs)))
        simp only [hIdef]
        linarith only [this]
      have h2 : K s - K r = ∫ u in r..s, k u := by
        have := intervalIntegral.integral_add_adjacent_intervals
          (hk'.mono_set (hi 0 r h00 (hsub hr))) (hk'.mono_set (hi r s (hsub hr) (hsub hs)))
        simp only [hKdef]
        linarith only [this]
      rw [h1, h2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hrs (hkf.mono_set (hi r s (hsub hr) (hsub hs)))
        ((hk'.mono_set (hi r s (hsub hr) (hsub hs))).const_mul _) fun u hu => ?_
      have huτ : u ∈ Icc 0 τ := ⟨hr.1.trans hu.1, hu.2.trans hs.2⟩
      have hfu : f u ≤ I s := (hfI u (hsub huτ)).trans (hImono (hsub huτ) (hsub hs) hu.2)
      rw [mul_comm (Real.negMulLog (I s))]
      exact mul_le_mul_of_nonneg_left
        (gron_negMulLog_mono (hf0 u (hsubT (hsub huτ))) hfu (hIle s hs))
        (hk0 u (hsubT (hsub huτ)))
    have hIt : I t ≤ Real.exp (-1) := by
      by_contra hcon
      obtain ⟨τ, hτ, hIτ⟩ := intermediate_value_Icc ht.1 hIc
        ⟨hI0.le.trans ha1.le, (not_le.1 hcon).le⟩
      have h1 := core τ hτ hIτ.le
      have hKτ : K τ ≤ K T :=
        gron_primitive_mono hk hk0 (hsubT hτ) (right_mem_Icc.2 hT) (hτ.2.trans ht.2)
      have h2 := gron_rpow_lt ha ha1 (hKτ.trans_lt hK)
      exact absurd (h1.trans_lt h2) (by rw [hIτ]; exact lt_irrefl _)
    exact ⟨hfI t (right_mem_Icc.2 ht.1), core t (right_mem_Icc.2 ht.1) hIt⟩
  -- `f` never reaches `e⁻¹`
  have small : ∀ t ∈ Icc 0 T, f t < Real.exp (-1) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht, hft⟩ := hcon
    have hT : 0 ≤ T := ht.1.trans ht.2
    set B : Set ℝ := Icc 0 T ∩ f ⁻¹' Ici (Real.exp (-1)) with hB
    have hBc : IsClosed B := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBb : BddBelow B := ⟨0, fun x hx => hx.1.1⟩
    have hτ : sInf B ∈ B := hBc.csInf_mem ⟨t, ht, hft⟩ hBb
    set τ := sInf B with hτd
    have hτ0 : 0 < τ := by
      refine hτ.1.1.lt_of_ne fun h0 => ?_
      have : Real.exp (-1) ≤ f 0 := h0 ▸ hτ.2
      exact absurd (this.trans haf) (not_le.2 ha1)
    have hlt : ∀ r ∈ Ico 0 τ, f r < Real.exp (-1) := by
      intro r hr
      by_contra hr'
      have : τ ≤ r := csInf_le hBb ⟨⟨hr.1, hr.2.le.trans hτ.1.2⟩, not_lt.1 hr'⟩
      exact absurd hr.2 (not_lt.2 this)
    have hall : ∀ r ∈ Icc 0 τ, f r ≤ Real.exp (-1) := by
      intro r hr
      have hcl : closure (Ico 0 τ) = Icc 0 τ := closure_Ico hτ0.ne
      have hfc : ContinuousOn f (closure (Ico 0 τ)) := by
        rw [hcl]
        exact hf.mono (Icc_subset_Icc_right hτ.1.2)
      exact le_on_closure (fun x hx => (hlt x hx).le) hfc continuousOn_const (hcl ▸ hr)
    have h1 := main τ hτ.1 hall
    have hKτ : K τ ≤ K T := gron_primitive_mono hk hk0 hτ.1 (right_mem_Icc.2 hT) hτ.1.2
    have h2 := gron_rpow_lt ha ha1 (hKτ.trans_lt hK)
    exact absurd ((h1.1.trans h1.2).trans_lt h2) (not_lt.2 hτ.2)
  exact fun t ht => main t ht fun r hr => (small r ⟨hr.1, hr.2.trans ht.2⟩).le

/-- **The non-linear Gronwall inequality**, local form: the inequality
`f t ≤ f 0 + ∫_0^t k log(1/f) f` is assumed only as long as `f ≤ e⁻¹` on `[0, t]`, and
`∫_0^T k < log log (1 / f 0)` if `f 0 > 0`. Then `f t ≤ f 0 ^ exp(-∫_0^t k)` on `[0, T]`. -/
theorem nonlinear_gronwall_local {T : ℝ} (hT : 0 ≤ T) {f k : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hk0 : ∀ t ∈ Icc 0 T, 0 ≤ k t) (hk : IntervalIntegrable k volume 0 T)
    (h : ∀ t ∈ Icc 0 T, (∀ r ∈ Icc 0 t, f r ≤ Real.exp (-1)) →
      f t ≤ f 0 + ∫ r in (0 : ℝ)..t, k r * Real.log (1 / f r) * f r)
    (h0 : f 0 < Real.exp (-1))
    (hsmall : 0 < f 0 → ∫ r in (0 : ℝ)..T, k r < Real.log (Real.log (1 / f 0))) :
    ∀ t ∈ Icc 0 T, f t ≤ f 0 ^ Real.exp (-∫ r in (0 : ℝ)..t, k r) := by
  intro t ht
  rcases (hf0 0 (left_mem_Icc.2 hT)).eq_or_lt with hz | hpos
  · rw [← hz, Real.zero_rpow (Real.exp_pos _).ne']
    set e := Real.exp (-∫ r in (0 : ℝ)..t, k r) with he
    have hlim : Tendsto (fun a : ℝ => a ^ e) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 e (Or.inr (Real.exp_pos _).le)).tendsto
      rw [Real.zero_rpow (Real.exp_pos _).ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    set M := Real.exp (Real.exp ((∫ r in (0 : ℝ)..T, k r) + 1)) with hM
    have hM0 : 0 < M := Real.exp_pos _
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < min M⁻¹ (Real.exp (-1)) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (inv_pos.2 hM0) (Real.exp_pos _)))
    filter_upwards [hev, self_mem_nhdsWithin] with a ha (ha0 : 0 < a)
    have h1 : M < 1 / a := by
      rw [one_div]
      exact (lt_inv_comm₀ ha0 hM0).1 (ha.trans_le (min_le_left _ _))
    have h2 : Real.exp ((∫ r in (0 : ℝ)..T, k r) + 1) < Real.log (1 / a) := by
      have := Real.log_lt_log hM0 h1
      rwa [hM, Real.log_exp] at this
    have h3 : (∫ r in (0 : ℝ)..T, k r) + 1 < Real.log (Real.log (1 / a)) := by
      have := Real.log_lt_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    have := gron_strict hf hf0 hk0 hk h ha0 (hz ▸ ha0.le)
      (ha.trans_le (min_le_right _ _)) (by linarith only [h3]) t ht
    exact this.1.trans this.2
  · have := gron_strict hf hf0 hk0 hk h hpos le_rfl h0 (hsmall hpos) t ht
    exact this.1.trans this.2

/-- **Lemma 10.2** (`lem:gronwall`), the non-linear Gronwall inequality. For `f(0) = 0` the time
condition of the paper is empty. -/
theorem nonlinear_gronwall {T : ℝ} (hT : 0 ≤ T) {f k : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t) (hk0 : ∀ t ∈ Icc 0 T, 0 ≤ k t)
    (hk : IntervalIntegrable k volume 0 T)
    (h : ∀ t ∈ Icc 0 T, f t ≤ f 0 + ∫ r in (0 : ℝ)..t, k r * Real.log (1 / f r) * f r)
    (h0 : f 0 ≤ 1 / 9000)
    (hsmall : 0 < f 0 → ∫ r in (0 : ℝ)..T, k r ≤ Real.log (Real.log (1 / f 0))) :
    ∀ t ∈ Icc 0 T, f t ≤ f 0 ^ Real.exp (-∫ r in (0 : ℝ)..t, k r) := by
  intro t ht
  have h00 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have h0e : f 0 < Real.exp (-1) := by
    refine h0.trans_lt ?_
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  have hsub : ∀ r ∈ Icc 0 T, Icc 0 r ⊆ Icc 0 T := fun r hr => Icc_subset_Icc_right hr.2
  have hk' : ∀ r ∈ Icc 0 T, IntervalIntegrable k volume 0 r := fun r hr =>
    hk.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
  set K : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, k r with hKdef
  -- the strict case on a smaller interval
  have strict : ∀ r ∈ Icc 0 T, (0 < f 0 → K r < Real.log (Real.log (1 / f 0))) →
      f r ≤ f 0 ^ Real.exp (-K r) := fun r hr hKr =>
    nonlinear_gronwall_local hr.1 (hf.mono (hsub r hr)) (fun u hu => hf0 u (hsub r hr hu))
      (fun u hu => hk0 u (hsub r hr hu)) (hk' r hr) (fun u hu _ => h u (hsub r hr hu)) h0e hKr
      r (right_mem_Icc.2 hr.1)
  rcases (hf0 0 h00).eq_or_lt with hz | hpos
  · exact strict t ht fun hc => absurd hz hc.ne
  set L := Real.log (Real.log (1 / f 0)) with hL
  have hKm : MonotoneOn K (Icc 0 T) := gron_primitive_mono hk hk0
  have hKtL : K t ≤ L := (hKm ht (right_mem_Icc.2 hT) ht.2).trans (hsmall hpos)
  rcases hKtL.lt_or_eq with hlt | heq
  · exact strict t ht fun _ => hlt
  -- the equality case
  have hw : 1 < Real.log (1 / f 0) := by
    have := (Real.log_lt_iff_lt_exp hpos).2 h0e
    rw [one_div, Real.log_inv]
    linarith only [this]
  have hL0 : 0 < L := Real.log_pos hw
  have hg : f 0 ^ Real.exp (-L) = Real.exp (-1) := by
    have hw0 : 0 < Real.log (1 / f 0) := one_pos.trans hw
    rw [Real.rpow_def_of_pos hpos, Real.exp_neg L, hL, Real.exp_log hw0, one_div, Real.log_inv]
    have : Real.log (f 0) ≠ 0 := by
      rw [one_div, Real.log_inv] at hw0
      linarith only [hw0]
    rw [inv_neg, mul_neg, mul_inv_cancel₀ this]
  change f t ≤ f 0 ^ Real.exp (-K t)
  rw [heq, hg]
  have htsub : Icc 0 t ⊆ Icc 0 T := hsub t ht
  have h0t : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.2 ht.1
  have hKc : ContinuousOn K (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hk' t ht) (left_mem_uIcc)
    rwa [uIcc_of_le ht.1] at this
  set B : Set ℝ := Icc 0 t ∩ K ⁻¹' Ici L with hB
  have hBc : IsClosed B := hKc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hBb : BddBelow B := ⟨0, fun x hx => hx.1.1⟩
  have hτ : sInf B ∈ B := hBc.csInf_mem ⟨t, right_mem_Icc.2 ht.1, heq.ge⟩ hBb
  set τ := sInf B with hτd
  have hτ0 : 0 < τ := by
    refine hτ.1.1.lt_of_ne fun h' => ?_
    have h1 : L ≤ K 0 := h' ▸ hτ.2
    rw [show K 0 = 0 by simp [hKdef]] at h1
    exact absurd hL0 (not_lt.2 h1)
  have hcl : closure (Ico 0 τ) = Icc 0 τ := closure_Ico hτ0.ne
  have hτsub : Icc 0 τ ⊆ Icc 0 T := (Icc_subset_Icc_right hτ.1.2).trans htsub
  have hkf : IntervalIntegrable (fun r => k r * Real.negMulLog (f r)) volume 0 t := by
    refine (hk' t ht).mul_continuousOn ?_
    rw [uIcc_of_le ht.1]
    exact Real.continuous_negMulLog.comp_continuousOn (hf.mono htsub)
  have hi : ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 t, uIcc x y ⊆ uIcc 0 t := fun x hx y hy =>
    uIcc_subset_uIcc (by rwa [uIcc_of_le ht.1]) (by rwa [uIcc_of_le ht.1])
  set I : ℝ → ℝ := fun t => f 0 + ∫ r in (0 : ℝ)..t, k r * Real.negMulLog (f r) with hIdef
  have hlt : ∀ r ∈ Ico 0 τ, I r ≤ Real.exp (-1) ∧ f r ≤ Real.exp (-1) := by
    intro r hr
    have hrT : r ∈ Icc 0 T := hτsub ⟨hr.1, hr.2.le⟩
    have hKr : K r < L := by
      by_contra hc
      have : τ ≤ r := csInf_le hBb ⟨⟨hr.1, hr.2.le.trans hτ.1.2⟩, not_lt.1 hc⟩
      exact absurd hr.2 (not_lt.2 this)
    have := gron_strict (hf.mono (hsub r hrT)) (fun u hu => hf0 u (hsub r hrT hu))
      (fun u hu => hk0 u (hsub r hrT hu)) (hk' r hrT) (fun u hu _ => h u (hsub r hrT hu))
      hpos le_rfl h0e hKr r (right_mem_Icc.2 hr.1)
    have h2 := gron_rpow_lt hpos h0e hKr
    exact ⟨this.2.trans h2.le, (this.1.trans this.2).trans h2.le⟩
  have hIτ : I τ ≤ Real.exp (-1) := by
    have hIc : ContinuousOn I (closure (Ico 0 τ)) := by
      have := intervalIntegral.continuousOn_primitive_interval' hkf (left_mem_uIcc)
      rw [uIcc_of_le ht.1] at this
      rw [hcl]
      exact (continuousOn_const.add this).mono (Icc_subset_Icc_right hτ.1.2)
    exact le_on_closure (fun x hx => (hlt x hx).1) hIc continuousOn_const
      (hcl ▸ right_mem_Icc.2 hτ.1.1)
  have hKτ : K τ = L :=
    le_antisymm (heq ▸ hKm (htsub hτ.1) ht hτ.1.2) hτ.2
  have hzero : (∫ r in τ..t, k r * Real.negMulLog (f r)) = 0 := by
    have htt : t ∈ Icc 0 t := right_mem_Icc.2 ht.1
    have hkτ : IntervalIntegrable k volume τ t := (hk' t ht).mono_set (hi τ hτ.1 t htt)
    have h1 : (∫ r in τ..t, k r) = 0 := by
      have := intervalIntegral.integral_add_adjacent_intervals
        ((hk' t ht).mono_set (hi 0 h0t τ hτ.1)) hkτ
      change K τ + _ = K t at this
      linarith only [this, hKτ, heq]
    have h2 : k =ᵐ[volume.restrict (Ioc τ t)] 0 := by
      refine (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hτ.1.2 ?_ hkτ).1 h1
      refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
      exact hk0 u (htsub ⟨hτ.1.1.trans hu.1.le, hu.2⟩)
    rw [intervalIntegral.integral_of_le hτ.1.2]
    refine integral_eq_zero_of_ae (h2.mono fun u hu => ?_)
    simp only [hu, Pi.zero_apply, zero_mul]
  have h1 := h t ht
  have h2 : (∫ u in (0 : ℝ)..t, k u * Real.log (1 / f u) * f u) =
      ∫ u in (0 : ℝ)..t, k u * Real.negMulLog (f u) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [one_div, Real.log_inv, Real.negMulLog]
    ring
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hkf.mono_set (hi 0 h0t τ hτ.1)) (hkf.mono_set (hi τ hτ.1 t (right_mem_Icc.2 ht.1)))
  rw [h2, ← h3, hzero, add_zero] at h1
  exact h1.trans hIτ

end Magnetic
