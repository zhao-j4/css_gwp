module

public import css_gwp.Continuation.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import css_gwp.Continuation.HigherEnergy
import css_gwp.Continuation.Charge
import css_gwp.Continuation.Gronwall.Control
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The covariant energy estimate (4.1) and its integrated form

`d/dt 𝓔^N ≤ C 𝓒 𝓔^N` for smooth solutions: the Gauss tension field is transported, the charge
density is estimated by Proposition 4.8 and the covariant derivatives by Proposition 4.7.
Gronwall's inequality gives `𝓔^N(t) ≤ 𝓔^N(s) exp (C ∫_s^t 𝓒)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The covariant energy estimate (4.1) of Theorem 4.2. -/
theorem energy_estimate (lam : ℝ) (N : ℕ) (hN : 1 ≤ N) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : ℝ) (A : HConn) (φ : HPlane → ℂ) (X : ℝ → FEConfig), IsSmoothSolution lam T A φ X →
      (∀ t ∈ Icc 0 T, controlAt A φ t < ⊤) ∧
      ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (energyAt N A φ) t ∧
        deriv (energyAt N A φ) t ≤ C * (controlAt A φ t).toReal * energyAt N A φ t := by
  have hex : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ n →
      ∀ (T : ℝ) (A : HConn) (φ : HPlane → ℂ) (X : ℝ → FEConfig), IsSmoothSolution lam T A φ X →
        ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s => covSq n (sliceA A s) (sl φ s)) t ∧
          |deriv (fun s => covSq n (sliceA A s) (sl φ s)) t| ≤
            C * (controlAt A φ t).toReal *
              (gradSq n (slG A φ t) + covSq n (sliceA A t) (sl φ t))) := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨C, hC, h⟩ := higher_energy lam n hn
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hn⟩
  choose C hC0 hC using hex
  set K : ℝ := ∑ n ∈ Finset.Icc 1 N, C n with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun n _ => hC0 n
  refine ⟨4 + K, by linarith, fun T A φ X h => ⟨fun t ht => h.controlAt_lt_top ht,
    fun t ht => ?_⟩⟩
  have htI := Ioo_subset_Icc_self ht
  set k : ℝ := (controlAt A φ t).toReal with hk
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  set c : ℝ := ∑ n ∈ Finset.range (N + 1), gradSq n (slG A φ t) with hc
  have hE : ∀ᶠ s in 𝓝 t, energyAt N A φ s =
      chargeSq (sl φ s) + c + ∑ n ∈ Finset.Icc 1 N, covSq n (sliceA A s) (sl φ s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [hc, ← h.slG_eq_slG (Ioo_subset_Icc_self hs) htI]
    rfl
  have hch := charge_estimate h t ht
  have hcov : ∀ n ∈ Finset.Icc 1 N, _ := fun n hn =>
    hC n (Finset.mem_Icc.1 hn).1 T A φ X h t ht
  have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 N) fun n hn => (hcov n hn).1.hasDerivAt
  have hder := ((hch.1.hasDerivAt.add_const c).add hsum).congr_of_eventuallyEq hE
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.deriv]
  -- the parts of the energy
  set Ec : ℝ := ∑ n ∈ Finset.Icc 1 N, covSq n (sliceA A t) (sl φ t) with hEc
  set Eg : ℝ := ∑ n ∈ Finset.Icc 1 N, gradSq n (slG A φ t) with hEg
  have hEt : energyAt N A φ t = chargeSq (sl φ t) + c + Ec := hE.self_of_nhds
  have hch0 : 0 ≤ chargeSq (sl φ t) := chargeSq_nonneg _
  have hEc0 : 0 ≤ Ec := Finset.sum_nonneg fun _ _ => covSq_nonneg _ _ _
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => gradSq_nonneg _ _
  have hEgc : Eg ≤ c := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => gradSq_nonneg _ _
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_range]
    omega
  have h1c : covSq 1 (sliceA A t) (sl φ t) ≤ Ec :=
    Finset.single_le_sum (f := fun n => covSq n (sliceA A t) (sl φ t))
      (fun _ _ => covSq_nonneg _ _ _) (Finset.mem_Icc.2 ⟨le_rfl, hN⟩)
  have hsup : (eLpNorm (sl φ t) ⊤ volume).toReal ^ 2 ≤ k := by
    rw [hk, ← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (h.controlAt_lt_top htI).ne le_add_self
  have d1 : deriv (fun s => chargeSq (sl φ s)) t ≤ 4 * k * Ec :=
    (le_abs_self _).trans (hch.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsup (by norm_num))
      h1c (covSq_nonneg _ _ _) (by positivity)))
  have d2 : ∑ n ∈ Finset.Icc 1 N, deriv (fun s => covSq n (sliceA A s) (sl φ s)) t ≤
      K * k * (Eg + Ec) := by
    have e : K * k * (Eg + Ec) = ∑ n ∈ Finset.Icc 1 N,
        K * k * (gradSq n (slG A φ t) + covSq n (sliceA A t) (sl φ t)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [e]
    refine Finset.sum_le_sum fun n hn => (le_abs_self _).trans ((hcov n hn).2.trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hk0)
      (add_nonneg (gradSq_nonneg _ _) (covSq_nonneg _ _ _))
    exact Finset.single_le_sum (f := C) (fun n _ => hC0 n) hn
  rw [hEt]
  have e1 : 4 * k * Ec ≤ 4 * k * (chargeSq (sl φ t) + c + Ec) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : K * k * (Eg + Ec) ≤ K * k * (chargeSq (sl φ t) + c + Ec) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK0 hk0)
  refine (add_le_add d1 d2).trans ((add_le_add e1 e2).trans_eq ?_)
  ring

/-- Gronwall's inequality for `E' ≤ C g E` with a continuous coefficient `g`. -/
private lemma le_mul_exp_integral {E g : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b)
    (hE : ∀ r ∈ Icc a b, DifferentiableAt ℝ E r) (hg : ContinuousOn g (Icc a b))
    (hb : ∀ r ∈ Icc a b, deriv E r ≤ C * g r * E r) :
    E b ≤ E a * Real.exp (C * ∫ r in a..b, g r) := by
  set g' : ℝ → ℝ := IccExtend hab (domRestrict (Icc a b) g) with hg'
  have hg'c : Continuous g' := hg.domRestrict.Icc_extend'
  have hgg : ∀ r ∈ Icc a b, g' r = g r := fun r hr => by
    rw [hg', IccExtend_of_mem _ _ hr]
    rfl
  set G : ℝ → ℝ := fun t => ∫ r in a..t, g' r with hG
  have hGd : ∀ r, HasDerivAt G (g' r) r := fun r => (hg'c.integral_hasStrictDerivAt a r).hasDerivAt
  set h : ℝ → ℝ := fun r => E r * Real.exp (-(C * G r)) with hh
  have hhd : ∀ r ∈ Icc a b, HasDerivAt h
      ((deriv E r - C * g r * E r) * Real.exp (-(C * G r))) r := by
    intro r hr
    have h1 := (hE r hr).hasDerivAt.mul (((hGd r).const_mul C).neg.exp)
    refine h1.congr_deriv ?_
    simp only [Pi.neg_apply, hgg r hr]
    ring
  have hanti : AntitoneOn h (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun r hr => (hhd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hhd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr => ?_
    rw [(hhd r (interior_subset hr)).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have := hb r (interior_subset hr)
    linarith
  have h1 := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hGa : G a = 0 := intervalIntegral.integral_same
  have hGb : G b = ∫ r in a..b, g r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hab] at hr
    exact hgg r hr
  simp only [hh, hGa, mul_zero, neg_zero, Real.exp_zero, mul_one, hGb] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (C * ∫ r in a..b, g r)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2

/-- The integrated form of (4.1), by Gronwall's inequality. -/
theorem energy_gronwall (lam : ℝ) (N : ℕ) (hN : 1 ≤ N) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : ℝ) (A : HConn) (φ : HPlane → ℂ) (X : ℝ → FEConfig), IsSmoothSolution lam T A φ X →
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, energyAt N A φ t ≤
        energyAt N A φ s * Real.exp (C * (∫⁻ r in Ioo s t, controlAt A φ r).toReal) := by
  obtain ⟨C, hC0, hC⟩ := energy_estimate lam N hN
  refine ⟨C, hC0, fun T A φ X h s hs t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | hst
  · simp
  have hT : 0 < T := hs.1.trans_lt (hst.trans_le ht.2)
  obtain ⟨M, hM, hMb⟩ := h.exists_controlAt_le hT.le
  set I : ℝ≥0∞ := ∫⁻ r in Ioo s t, controlAt A φ r with hI
  have hIoo : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Ioo hs.1 ht.2
  have hItop : I ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := M * volume (Ioo s t))
      (ENNReal.mul_ne_top hM (by simp)) ?_
    rw [hI, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun r hr =>
      hMb r (Ioo_subset_Icc_self (hIoo hr))
  have hcont := h.continuousOn_energyAt hT N
  -- on compact subintervals of `(s, t)`
  have hmid : ∀ a b, s < a → a ≤ b → b < t →
      energyAt N A φ b ≤ energyAt N A φ a * Real.exp (C * I.toReal) := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Ioo s t := Icc_subset_Ioo ha hb
    have hsub' : Icc a b ⊆ Ioo 0 T := hsub.trans hIoo
    have hg : ContinuousOn (fun r => (controlAt A φ r).toReal) (Icc a b) :=
      h.continuousOn_controlAt.mono hsub'
    have h1 := le_mul_exp_integral (E := energyAt N A φ)
      (g := fun r => (controlAt A φ r).toReal) (C := C) hab
      (fun r hr => ((hC T A φ X h).2 r (hsub' hr)).1) hg
      (fun r hr => ((hC T A φ X h).2 r (hsub' hr)).2)
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ?_ hC0)) (energyAt_nonneg _ _ _ _))
    have hsubc : Ioc a b ⊆ Ioo s t := Ioc_subset_Icc_self.trans hsub
    have hfin : ∀ᵐ r ∂volume.restrict (Ioc a b), controlAt A φ r < ⊤ :=
      (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr =>
        h.controlAt_lt_top (Ioo_subset_Icc_self (hIoo (hsubc hr))))
    have hm : AEStronglyMeasurable (fun r => (controlAt A φ r).toReal)
        (volume.restrict (Ioc a b)) :=
      (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    rw [intervalIntegral.integral_of_le hab,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun r => ENNReal.toReal_nonneg) hm]
    refine ENNReal.toReal_mono hItop (le_trans (le_of_eq ?_) (lintegral_mono_set hsubc))
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with r hr
    exact ENNReal.ofReal_toReal hr.ne
  -- the endpoints
  set d : ℕ → ℝ := fun n => (t - s) / (n + 3) with hd
  have hd0 : ∀ n, 0 < d n := fun n => div_pos (sub_pos.2 hst) (by positivity)
  have hd3 : ∀ n, 3 * d n ≤ t - s := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [hd]
    change 3 * ((t - s) / (n + 3)) ≤ t - s
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sub_pos.2 hst]
  have hdl : Tendsto d atTop (𝓝 0) := by
    have h3 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (3 : ℝ)))
    exact h3.const_div_atTop (t - s)
  have hIcc : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
  have hlim : ∀ (u : ℕ → ℝ) (a : ℝ), a ∈ Icc s t → (∀ n, u n ∈ Icc s t) →
      Tendsto u atTop (𝓝 a) →
      Tendsto (fun n => energyAt N A φ (u n)) atTop (𝓝 (energyAt N A φ a)) := by
    intro u a ha hu hul
    refine (hcont a (hIcc ha)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hul, ?_⟩)
    exact Eventually.of_forall fun n => hIcc (hu n)
  have hl1 : Tendsto (fun n => s + d n) atTop (𝓝 s) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdl
  have hl2 : Tendsto (fun n => t - d n) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdl
  refine le_of_tendsto_of_tendsto
    (hlim _ t (right_mem_Icc.2 hst.le) (fun n => ?_) hl2)
    ((hlim _ s (left_mem_Icc.2 hst.le) (fun n => ?_) hl1).mul_const _)
    (Eventually.of_forall fun n => hmid _ _ (by linarith [hd0 n])
      (by linarith [hd0 n, hd3 n]) (by linarith [hd0 n]))
  · exact ⟨by linarith [hd0 n, hd3 n], by linarith [hd0 n]⟩
  · exact ⟨by linarith [hd0 n], by linarith [hd0 n, hd3 n]⟩

end Magnetic
