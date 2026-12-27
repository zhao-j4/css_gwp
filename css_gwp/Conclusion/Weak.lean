module

public import css_gwp.Conclusion.Defs
import css_gwp.Conclusion.Envelopes.Data
import css_gwp.Conclusion.Smooth.Coulomb
import css_gwp.Difference.Main
import css_gwp.Difference.Distance
import css_gwp.Caloric.MetricEquivalence

/-!
# Section 11: smooth solutions with convergent data are Cauchy in the weak distance

`ct_weak_cauchy`: for a sequence of smooth solutions of (dP-CSS) in caloric-temporal gauge whose
data converge in `𝔈`, the weak distance between two of them tends to zero uniformly in time, (11.2).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

private lemma weak_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq (∑ i ∈ s, f i), Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul' le_rfl (Finset.single_le_sum (fun _ _ => zero_le) hi)

private lemma weak_sq_add (a b : ℝ≥0∞) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  rw [add_sq]
  exact add_le_add le_self_add le_rfl

/-- The integral of the square of a weighted function against `ds/s` is bounded by the square of
its `L²_{ds/s}` norm. -/
private lemma weak_lintegral_le (S : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo 0 S, g s ^ 2 * ENNReal.ofReal s⁻¹ ≤ scaleNorm (Ioo 0 S) 2 g ^ 2 := by
  by_cases hm : AEStronglyMeasurable g (heatMeasure (Ioo 0 S))
  swap
  · rw [scaleNorm, eLpNorm_of_not_aestronglyMeasurable hm, ENNReal.top_pow two_ne_zero]
    exact le_top
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := heatMeasure (Ioo 0 S)) (f := g)
    (p := 2) two_ne_zero hm
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two, eNorm_eq_self] at h1
  rw [scaleNorm, h1, heatMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact (lintegral_congr fun s => mul_comm _ _).le

/-- The sum of the squares of the norms is bounded by the square of the sum of the norms. -/
private lemma weak_sqDistE0_le (N M : ℕ) (S : ℝ) (X X' : ℝ → ℝ → FEConfig) (A A' : DConn)
    (φ φ' : DSpace → ℂ) (t : ℝ) :
    sqDistE0 N M S X X' A A' φ φ' t ≤
      distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t)
        ^ 2 := by
  set a1 := ∑ m ∈ Finset.range (N + 2), scaleNorm (Ioo 0 S) 2
    (pathNormDiff (A.slice t) (A'.slice t) 0 (m + 1) 2 (dslice φ t) (dslice φ' t)) with ha1
  set a2 := eLpNorm (fun x => (X t 0).G x - (X' t 0).G x) 2 volume with ha2
  set a3 := ∑ m ∈ Finset.range (M + 1), planeNormDiff (A.slice t S) (A'.slice t S) (m + 1) 2
    (dslice φ t S) (dslice φ' t S) with ha3
  set a4 := ∑ k, eLpNorm (fun x => A.slice t S x (e k) - A'.slice t S x (e k)) 4 volume with ha4
  set a5 := ∑ m ∈ Finset.range (M + 1), ∑ k, gradNorm (m + 1) 2
    fun x => A.slice t S x (e k) - A'.slice t S x (e k) with ha5
  set a6 := eLpNorm (fun x => dslice φ t S x - dslice φ' t S x) ⊤ volume with ha6
  have b1 : highDiff N S A A' φ φ' t ≤ a1 ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun m _ => ?_) (weak_sum_sq_le _ _)
    refine le_trans ?_ (weak_lintegral_le S _)
    have hle : ∀ s ∈ Ioo 0 S, ∑ J : Fin (m + 1) → Fin 2,
        ENNReal.ofReal (s ^ ((m : ℝ) + 1)) *
          eLpNorm (sl (covDiff A A' φ φ' s (List.ofFn J)) t) 2 volume ^ 2 * ENNReal.ofReal s⁻¹ ≤
        pathNormDiff (A.slice t) (A'.slice t) 0 (m + 1) 2 (dslice φ t) (dslice φ' t) s ^ 2 *
          ENNReal.ofReal s⁻¹ := by
      intro s hs
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      refine mul_le_mul' ?_ le_rfl
      have hpow : ENNReal.ofReal (s ^ (0 + ((m + 1 : ℕ) : ℝ) / 2)) ^ 2 =
          ENNReal.ofReal (s ^ ((m : ℝ) + 1)) := by
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hs.1.le _), ← Real.rpow_mul_natCast hs.1.le]
        congr 2
        push_cast
        ring
      unfold pathNormDiff planeNormDiff
      rw [mul_pow, hpow]
      exact mul_le_mul' le_rfl (weak_sum_sq_le _ _)
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo hle)
    -- the sum of the integrals is at most the integral of the sum
    have hsum : ∀ (u : Finset (Fin (m + 1) → Fin 2)) (f : (Fin (m + 1) → Fin 2) → ℝ → ℝ≥0∞),
        ∑ J ∈ u, ∫⁻ s in Ioo 0 S, f J s ≤ ∫⁻ s in Ioo 0 S, ∑ J ∈ u, f J s := by
      intro u f
      induction u using Finset.cons_induction with
      | empty => simp
      | cons a u ha ih =>
        simp only [Finset.sum_cons]
        exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
    exact hsum _ _
  have b3 : lowDiff M S A A' φ φ' t ≤ a3 ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun m _ => ?_) (weak_sum_sq_le _ _)
    exact weak_sum_sq_le _ (fun J : Fin (m + 1) → Fin 2 =>
      eLpNorm (sl (covDiff A A' φ φ' S (List.ofFn J)) t) 2 volume)
  have b4 : (∑ k, eLpNorm (fun x => A.pot t S k x - A'.pot t S k x) 4 volume ^ 2) ≤ a4 ^ 2 :=
    weak_sum_sq_le _ (fun k => eLpNorm (fun x => A.pot t S k x - A'.pot t S k x) 4 volume)
  have b5 : (∑ m ∈ Finset.range (M + 1), ∑ k, ∑ J : Fin (m + 1) → Fin 2,
      eLpNorm (iterD e (List.ofFn J) fun x => A.pot t S k x - A'.pot t S k x) 2 volume ^ 2)
      ≤ a5 ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun m _ => ?_) (weak_sum_sq_le _ _)
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (weak_sum_sq_le _ _)
    exact weak_sum_sq_le _ (fun J : Fin (m + 1) → Fin 2 =>
      eLpNorm (iterD e (List.ofFn J) fun x => A.pot t S k x - A'.pot t S k x) 2 volume)
  have hsum : distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
      (dslice φ' t) = a1 + a2 + a3 + (a4 + a5) + a6 := rfl
  rw [hsum, sqDistE0]
  calc highDiff N S A A' φ φ' t + a2 ^ 2 + lowDiff M S A A' φ φ' t +
        (∑ k, eLpNorm (fun x => A.pot t S k x - A'.pot t S k x) 4 volume ^ 2) +
        (∑ m ∈ Finset.range (M + 1), ∑ k, ∑ J : Fin (m + 1) → Fin 2,
          eLpNorm (iterD e (List.ofFn J) fun x => A.pot t S k x - A'.pot t S k x) 2 volume ^ 2) +
        a6 ^ 2
      ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 := by gcongr
    _ = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + (a4 ^ 2 + a5 ^ 2) + a6 ^ 2 := by ring
    _ ≤ (a1 + a2) ^ 2 + a3 ^ 2 + (a4 + a5) ^ 2 + a6 ^ 2 := by
        gcongr <;> exact weak_sq_add _ _
    _ ≤ (a1 + a2 + a3) ^ 2 + (a4 + a5) ^ 2 + a6 ^ 2 := by
        gcongr; exact weak_sq_add _ _
    _ ≤ (a1 + a2 + a3 + (a4 + a5)) ^ 2 + a6 ^ 2 := by
        gcongr; exact weak_sq_add _ _
    _ ≤ (a1 + a2 + a3 + (a4 + a5) + a6) ^ 2 := weak_sq_add _ _

/-- The map from `dist_𝔈` of Coulomb data to the weak distance, for all times. (11.2) -/
theorem ct_weak_cauchy {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S) {N M : ℕ}
    (hM : 1 ≤ M) (hMN : M ≤ N) (hN : 2 ≤ N) {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ}
    {X : ℕ → ℝ → ℝ → FEConfig} {X₀ : FEConfig} (h : IsSmoothCTSeq lam T S Γ A φ X X₀) :
    Tendsto (fun p : ℕ × ℕ => ⨆ t ∈ Icc 0 T, distPathE0 N M S (X p.1 t 0) (X p.2 t 0)
      ((A p.1).slice t) ((A p.2).slice t) (dslice (φ p.1) t) (dslice (φ p.2) t)) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  choose B ψ hext heq using fun n => weakStep_slice hlam hT hS (h.sol n) h0
  -- the data
  obtain ⟨Ka, -, ha, -⟩ := weakStep_bounded lam h.conv
  obtain ⟨C1, hC1⟩ := distE1_le_distE (S := S) hlam (Ka + Ka) N M
  obtain ⟨C0, hC0⟩ := distE0_le_distE1 (S := S) hlam (N := N) (one_le_two.trans hN) M
  set P : ℕ × ℕ → ℝ≥0∞ := fun p => distPathE0 N M S (X p.1 0 0) (X p.2 0 0)
    ((A p.1).slice 0) ((A p.2).slice 0) (dslice (φ p.1) 0) (dslice (φ p.2) 0) with hP
  have hPle : ∀ p, P p ≤ (C0 : ℝ≥0∞) * ((C1 : ℝ≥0∞) * distE (X p.1 0 0) (X p.2 0 0)) := by
    intro p
    have e : P p = distE0 N M S (X p.1 0 0) (X p.2 0 0) (B p.1) (B p.2) (ψ p.1) (ψ p.2) :=
      ((heq p.1).distE0_eq (heq p.2) hS N M _ _).symm
    rw [e]
    refine (hC0 _ _ _ _ _ _ (hext p.1) (hext p.2) ((h.sol p.1).isCoulomb hT hS)
      ((h.sol p.2).isCoulomb hT hS)).trans (mul_le_mul' le_rfl ?_)
    refine hC1 _ _ _ _ _ _ (hext p.1) (hext p.2) ?_
    rw [ENNReal.coe_add]
    exact add_le_add (ha p.1) (ha p.2)
  have hPt : Tendsto P atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (weakStep_cauchy h.conv)
      (a := (C1 : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top)) (a := (C0 : ℝ≥0∞))
      (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero, mul_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) hPle
  -- the weak distance of the data
  set Q : ℕ × ℕ → ℝ≥0∞ := fun p => sqDistE0 N M S (X p.1) (X p.2) (A p.1) (A p.2) (φ p.1)
    (φ p.2) 0 with hQ
  have hQt : Tendsto Q atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.pow (n := 2) hPt
    rw [zero_pow two_ne_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun p => weak_sqDistE0_le _ _ _ _ _ _ _ _ _ _
  set d : ℕ × ℕ → ℝ := fun p => Real.sqrt (Q p).toReal with hd
  have hdt : Tendsto d atTop (𝓝 0) := by
    have h1 : Tendsto (fun p => (Q p).toReal) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hQt
    have h2 := h1.sqrt
    rwa [Real.sqrt_zero] at h2
  obtain ⟨κ, Ts, hκ, -, hTs, hweak⟩ := weak_continuity (S := S) hlam hS hM hMN hN Γ
  obtain ⟨C2, hC2⟩ := distPathE0_sq_le N M
  set E : ℝ := Real.exp (-(κ * (1 + T ^ 2))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the bound for the weak distance
  have hbound : ∀ᶠ p in atTop, (⨆ t ∈ Icc 0 T, distPathE0 N M S (X p.1 t 0) (X p.2 t 0)
      ((A p.1).slice t) ((A p.2).slice t) (dslice (φ p.1) t) (dslice (φ p.2) t)) ≤
        ((C2 : ℝ≥0∞) + 1) * ENNReal.ofReal (d p ^ E) := by
    have hTsd : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → T ≤ Ts r :=
      eventually_nhdsWithin_iff.1 (hTs.eventually_ge_atTop T)
    have hQ1 : ∀ᶠ p in atTop, Q p < 1 := hQt.eventually (gt_mem_nhds one_pos)
    filter_upwards [hdt.eventually hTsd, hQ1,
      hdt.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num))] with p hp hQp hdp
    have hd0 : 0 ≤ d p := Real.sqrt_nonneg _
    have hd2 : d p ^ 2 = (Q p).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hd9 : d p ^ 2 ≤ 1 / 9000 :=
      (pow_le_pow_left₀ hd0 hdp 2).trans (by norm_num)
    have hQ0 : Q p = ENNReal.ofReal (d p ^ 2) := by
      rw [hd2, ENNReal.ofReal_toReal (hQp.trans ENNReal.one_lt_top).ne]
    have hw := hweak T (A p.1) (A p.2) (φ p.1) (φ p.2) (X p.1) (X p.2) hT (h.sol p.1).dp
      (h.sol p.2).dp (h.sol p.1).gauge (h.sol p.2).gauge (h.sol p.1).coulomb
      (h.sol p.2).coulomb (h.gauss p.1) (h.gauss p.2) (d p) hd0 hd9 hQ0 hp
    refine iSup₂_le fun t ht => ?_
    set q := sqDistE0 N M S (X p.1) (X p.2) (A p.1) (A p.2) (φ p.1) (φ p.2) t with hq
    set y := ENNReal.ofReal (d p ^ E) with hy
    have h1 : q ^ (1 / 2 : ℝ) ≤ y := by
      refine (hw t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      refine Real.rpow_le_rpow_of_exponent_ge' hd0 (hdp.trans (by norm_num)) hE0.le ?_
      refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hκ.le))
      exact add_le_add le_rfl (pow_le_pow_left₀ ht.1 ht.2 2)
    have h2 : q ≤ y ^ 2 := by
      have := pow_le_pow_left' h1 2
      rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at this
    have h3 := hC2 lam T S (A p.1) (A p.2) (φ p.1) (φ p.2) (X p.1) (X p.2) t hT hS (h.sol p.1).dp
      (h.sol p.2).dp ht
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h3.trans ?_)
    rw [mul_pow]
    refine mul_le_mul' ?_ h2
    exact le_self_add.trans (le_self_pow₀ le_add_self two_ne_zero)
  have hlim : Tendsto (fun p => ((C2 : ℝ≥0∞) + 1) * ENNReal.ofReal (d p ^ E)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p => d p ^ E) atTop (𝓝 0) := by
      have := hdt.rpow_const (p := E) (Or.inr hE0.le)
      rwa [Real.zero_rpow hE0.ne'] at this
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    have h3 := ENNReal.Tendsto.const_mul h2 (a := (C2 : ℝ≥0∞) + 1)
      (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩))
    rwa [mul_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) hbound

end Magnetic
