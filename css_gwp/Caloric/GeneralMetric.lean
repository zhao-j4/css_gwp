module

public import css_gwp.Caloric.ExtDefs
import css_gwp.Caloric.GeneralMetric.Jets
import css_gwp.Caloric.ExtensionMap
import css_gwp.Caloric.TraceMap
import css_gwp.Caloric.TraceMap.Tools
import css_gwp.Caloric.MetricEquivalence
import css_gwp.Caloric.FrequencyEnvelope
import css_gwp.Caloric.Energy

/-!
# The metrics and frequency envelopes for general caloric extensions

The estimates of Sections 3.2 and 3.4 for `CaloricExt`. They follow from the estimates for smooth
representatives: the gauge function `χ` is mollified, the estimates are applied to the smooth
extensions `(B + dχ_n, e^{iχ_n} ψ)`, and `n → ∞`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {lam S : ℝ}

/-! ### Convergence of the distances of the data -/

private lemma gm_distA (E E' : CaloricExt lam S) :
    Near (distA E.X E'.X) fun n => distA (E.approxX n) (E'.approxX n) := by
  unfold distA
  refine Near.add (Near.sum _ fun k _ => ?_) (Near.sum _ fun j _ => Near.sum _ fun k _ => ?_)
  · exact near_eLpNorm_sub (by norm_num) (E.tendsto_a k) (E'.tendsto_a k) EventuallyEq.rfl
      EventuallyEq.rfl
  · exact near_eLpNorm_sub one_le_two (E.tendsto_da j k) (E'.tendsto_da j k) EventuallyEq.rfl
      EventuallyEq.rfl

private lemma gm_distDφ (E E' : CaloricExt lam S) :
    Near (distDφ E.X E'.X) fun n => distDφ (E.approxX n) (E'.approxX n) := by
  unfold distDφ
  exact Near.sum _ fun j _ => near_eLpNorm_sub one_le_two (E.tendsto_Dφ j) (E'.tendsto_Dφ j)
    EventuallyEq.rfl EventuallyEq.rfl

private lemma gm_distG (E E' : CaloricExt lam S) (n : ℕ) :
    distG (E.approxX n) (E'.approxX n) = distG E.X E'.X := by
  unfold distG
  congr 1
  · refine eLpNorm_congr_ae ?_
    filter_upwards [E.approxX_G n, E'.approxX_G n] with x h h'
    rw [h, h']
  · refine Finset.sum_congr rfl fun j _ => eLpNorm_congr_ae ?_
    filter_upwards [E.approxX_dG n j, E'.approxX_dG n j] with x h h'
    rw [h, h']

private lemma gm_phi (E E' : CaloricExt lam S) :
    Near (normL2Linf (fun x => E.X.φ x - E'.X.φ x))
      fun n => normL2Linf (fun x => (E.approxX n).φ x - (E'.approxX n).φ x) := by
  have ht := E.tendsto_phi.add E'.tendsto_phi
  rw [add_zero] at ht
  refine ⟨_, ht, fun n => ?_⟩
  set f := E.X.φ
  set f' := E'.X.φ
  set g := (E.approxX n).φ
  set g' := (E'.approxX n).φ
  refine ⟨?_, ?_⟩ <;> beta_reduce
  · have e : (fun x => g x - g' x) =
        fun x => (f x - f' x) + ((g x - f x) + (f' x - g' x)) := by
      funext x
      ring
    rw [e, normL2Linf_sub_comm g' f']
    exact (normL2Linf_add_le _ _).trans (add_le_add le_rfl (normL2Linf_add_le _ _))
  · have e : (fun x => f x - f' x) =
        fun x => (g x - g' x) + ((f x - g x) + (g' x - f' x)) := by
      funext x
      ring
    rw [e, normL2Linf_sub_comm g f]
    exact (normL2Linf_add_le _ _).trans (add_le_add le_rfl (normL2Linf_add_le _ _))

private lemma gm_distE (E E' : CaloricExt lam S) :
    Near (distE E.X E'.X) fun n => distE (E.approxX n) (E'.approxX n) := by
  unfold distE
  simp only [gm_distG E E']
  exact (((gm_distDφ E E').add (Near.refl _)).add (gm_distA E E')).add (gm_phi E E')

private lemma gm_dist1 (E E' : CaloricExt lam S) (hlam : 0 < lam) (N M : ℕ) :
    Near (E.dist1 N M E') fun n =>
      distE1 N M S (E.approxX n) (E'.approxX n) (E.approxB n) (E'.approxB n) (E.approxψ n)
        (E'.approxψ n) := by
  unfold CaloricExt.dist1 distE1
  simp only [gm_distG E E']
  refine ((((Near.sum _ fun m _ => ?_).add (Near.refl _)).add (Near.sum _ fun m _ => ?_)).add
    (gm_distA E E')).add ?_
  · exact CaloricExt.near_scaleNorm_parDiff E E' hlam m
  · exact CaloricExt.near_jetDiff E E' hlam m
  · exact CaloricExt.near_scalarDiff E E' hlam

/-- For large `n` the potentials of both approximations are bounded in `L⁴`. -/
private lemma gm_bound (E E' : CaloricExt lam S) {K : ℝ≥0}
    (hK : ∀ k, eLpNorm (E.X.a k) 4 volume ≤ K) (hK' : ∀ k, eLpNorm (E'.X.a k) 4 volume ≤ K) :
    ∀ᶠ n in atTop, ∑ k, eLpNorm ((E.approxX n).a k) 4 volume +
      ∑ k, eLpNorm ((E'.approxX n).a k) 4 volume ≤ ((4 * (K + 1) : ℝ≥0) : ℝ≥0∞) := by
  filter_upwards [E.eventually_approx_a hK, E'.eventually_approx_a hK'] with n h h'
  refine (add_le_add h h').trans_eq ?_
  push_cast
  ring

/-! ### The caloric extension map -/

/-- Scalar field difference at `s = S`. -/
theorem CaloricExt.phi_extend {lam S : ℝ} (hlam : 0 < lam) (K : ℝ≥0) : ∃ C : ℝ≥0,
    ∀ E E' : CaloricExt lam S, (∀ k, eLpNorm (E.X.a k) 4 volume ≤ K) →
      (∀ k, eLpNorm (E'.X.a k) 4 volume ≤ K) →
      eLpNorm (fun x => E.scalar S x - E'.scalar S x) ⊤ volume ≤
        C * (normL2Linf (fun x => E.X.φ x - E'.X.φ x) + distA E.X E'.X) := by
  obtain ⟨C, hC⟩ := Magnetic.phi_extend (S := S) hlam (4 * (K + 1))
  refine ⟨C, fun E E' hK hK' => ?_⟩
  refine (CaloricExt.near_scalarDiff E E' hlam).le_const_mul ((gm_phi E E').add (gm_distA E E')) C
    ((gm_bound E E' hK hK').mono fun n hn => ?_)
  exact hC _ _ _ _ _ _ (E.isSmoothExt_approx hlam n) (E'.isSmoothExt_approx hlam n) hn

/-- Parabolic smoothing differences. -/
theorem CaloricExt.heat_lip {lam S : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n : ℕ) : ∃ C : ℝ≥0,
    ∀ E E' : CaloricExt lam S, (∀ k, eLpNorm (E.X.a k) 4 volume ≤ K) →
      (∀ k, eLpNorm (E'.X.a k) 4 volume ≤ K) →
      supNorm (Ioc 0 S) (E.parDiff E' (-(1 / 2)) (n + 1) 2) +
          scaleNorm (Ioo 0 S) 2 (E.parDiff E' (-(1 / 2)) (n + 2) 2) ≤
        C * (distDφ E.X E'.X + distA E.X E'.X) := by
  obtain ⟨C, hC⟩ := Magnetic.heat_lip (S := S) hlam (4 * (K + 1)) n
  refine ⟨C, fun E E' hK hK' => ?_⟩
  refine ((CaloricExt.near_supNorm_parDiff E E' hlam n).add
    (CaloricExt.near_scaleNorm_parDiff E E' hlam n)).le_const_mul
    ((gm_distDφ E E').add (gm_distA E E')) C ((gm_bound E E' hK hK').mono fun k hk => ?_)
  exact hC _ _ _ _ _ _ (E.isSmoothExt_approx hlam k) (E'.isSmoothExt_approx hlam k) hk

/-! ### The caloric trace map -/

/-- Scalar field difference at `s = 0`. -/
theorem CaloricExt.phi_trace : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (E E' : CaloricExt lam S), 0 < lam →
    normL2Linf (fun x => E.X.φ x - E'.X.φ x) ≤
      C * (eLpNorm (fun x => E.scalar S x - E'.scalar S x) ⊤ volume +
        scaleNorm (Ioo 0 S) 2 (E.parDiff E' (-(1 / 2)) 2 2)) := by
  refine ⟨1, fun lam S E E' hlam => ?_⟩
  obtain ⟨hS, hS1, -⟩ := E.smoothExt.basic hlam
  refine (gm_phi E E').le_const_mul ((CaloricExt.near_scalarDiff E E' hlam).add
    (CaloricExt.near_scaleNorm_parDiff E E' hlam 0)) 1 (Eventually.of_forall fun n => ?_)
  obtain ⟨T, hT, hf⟩ := (E.isSmoothExt_approx hlam n).flow
  obtain ⟨T', hT', hf'⟩ := (E'.isSmoothExt_approx hlam n).flow
  have h := Magnetic.phi_trace hS (lt_min hT hT') (hf.mono (min_le_left _ _))
    (hf'.mono (min_le_right _ _))
  rw [ENNReal.coe_one, one_mul]
  refine h.trans (add_le_add le_rfl ?_)
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2
    (Real.rpow_le_one hS.le hS1.le (by norm_num)))

/-- Covariant gradient difference at `s = 0`. -/
theorem CaloricExt.covD_diff_trace {lam S : ℝ} (hlam : 0 < lam) : ∃ C : ℝ≥0,
    ∀ E E' : CaloricExt lam S, distDφ E.X E'.X ≤ C * (distA E.X E'.X + E.jetDiff E' 1 2 S +
      ∑ m ∈ Finset.range 3, scaleNorm (Ioo 0 S) 2 (E.parDiff E' (-(1 / 2)) (m + 2) 2)) := by
  obtain ⟨C, hC⟩ := Magnetic.covD_diff_trace (S := S) hlam
  refine ⟨C, fun E E' => ?_⟩
  refine (gm_distDφ E E').le_const_mul
    (((gm_distA E E').add (CaloricExt.near_jetDiff E E' hlam 0)).add
      (Near.sum _ fun m _ => CaloricExt.near_scaleNorm_parDiff E E' hlam m)) C
    (Eventually.of_forall fun n => ?_)
  exact hC _ _ _ _ _ _ (E.isSmoothExt_approx hlam n) (E'.isSmoothExt_approx hlam n)

/-! ### Equivalence of the metrics -/

/-- The caloric extension map is locally Lipschitz continuous. -/
theorem CaloricExt.dist1_le_distE {lam S : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (N M : ℕ) : ∃ C : ℝ≥0,
    ∀ E E' : CaloricExt lam S, (∀ k, eLpNorm (E.X.a k) 4 volume ≤ K) →
      (∀ k, eLpNorm (E'.X.a k) 4 volume ≤ K) →
      E.dist1 N M E' ≤ C * distE E.X E'.X := by
  obtain ⟨C, hC⟩ := distE1_le_distE (S := S) hlam (4 * (K + 1)) N M
  refine ⟨C, fun E E' hK hK' => ?_⟩
  refine (gm_dist1 E E' hlam N M).le_const_mul (gm_distE E E') C
    ((gm_bound E E' hK hK').mono fun n hn => ?_)
  exact hC _ _ _ _ _ _ (E.isSmoothExt_approx hlam n) (E'.isSmoothExt_approx hlam n) hn

/-- The caloric trace map is Lipschitz continuous. -/
theorem CaloricExt.distE_le_dist1 {lam S : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    ∃ C : ℝ≥0, ∀ E E' : CaloricExt lam S, distE E.X E'.X ≤ C * E.dist1 N M E' := by
  obtain ⟨C, hC⟩ := distE_le_distE1 (S := S) hlam hN M
  refine ⟨C, fun E E' => ?_⟩
  refine (gm_distE E E').le_const_mul (gm_dist1 E E' hlam N M) C (Eventually.of_forall fun n => ?_)
  exact hC _ _ _ _ _ _ (E.isSmoothExt_approx hlam n) (E'.isSmoothExt_approx hlam n)

/-! ### Frequency envelopes -/

/-- The envelope of `E` is the envelope of each approximation. -/
private lemma gm_env (E : CaloricExt lam S) (hlam : 0 < lam) (n : ℕ) (s : ℝ) :
    freqEnv lam S (E.approxX n) (E.approxB n) (E.approxψ n) s = E.env s := by
  obtain ⟨T, -, hT, hf⟩ := E.approx_exists_flow hlam
  have hθ := E.g.isSmoothGauge_moll n
  have hG : (E.approxX n).G = E.Y.G := gaugeConfig_G E.Y hθ
  have hE : (E.approxX n).higgsEnergy lam = E.Y.higgsEnergy lam :=
    gaugeConfig_higgsEnergy E.Y hθ lam
  have hr : ∀ r ∈ Ioc 0 S, rootProfile (E.approxX n) (E.approxB n) (E.approxψ n) r =
      rootProfile E.Y E.B E.ψ r := by
    intro r hr
    have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_lt hT⟩
    have hp : parNorm (E.approxB n) (-(1 / 2)) 2 2 (E.approxψ n) r =
        parNorm E.B (-(1 / 2)) 2 2 E.ψ r := by
      unfold parNorm
      refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
      have hc : Continuous fun x : Plane => iterCovD E.B ex (List.ofFn J) E.ψ (r, x) :=
        continuous_slice_of_continuousOn_slab
          (contDiffOn_iterCovD (isOpen_slab T) hf.ym.smooth hf.smooth ex _).continuousOn hrT
      rw [← eLpNorm_cphase_mul hθ.smooth.continuous hc.aestronglyMeasurable 2]
      refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
      exact iterCovD_gaugeA hθ.smooth hf.ym.smooth hf.smooth (List.ofFn J)
        (x := (r, x)) (mem_slab.2 hrT)
    unfold rootProfile energyProfile
    rw [hG, hp]
  unfold CaloricExt.env freqEnv maxEnv
  rw [hE]
  congr 1
  exact iSup_congr fun r => iSup_congr fun hr' => by rw [hr r hr']

/-- Local Lipschitz continuity of the frequency envelopes, for the metric on finite-energy
configurations. -/
theorem CaloricExt.env_lipschitz {lam S : ℝ} (hlam : 0 < lam) (K : ℝ≥0) : ∃ C : ℝ≥0,
    ∀ E E' : CaloricExt lam S, (∀ k, eLpNorm (E.X.a k) 4 volume ≤ K) →
      (∀ k, eLpNorm (E'.X.a k) 4 volume ≤ K) →
      scaleNorm (Ioo 0 S) 2 (fun s => (E.env s - E'.env s) + (E'.env s - E.env s)) ≤
        C * distE E.X E'.X := by
  obtain ⟨C, hC⟩ := freqEnv_stable hlam
  choose H hH using fun m => Magnetic.heat_lip (S := S) hlam (4 * (K + 1)) m
  set Q : ℝ≥0 := 7 + H 0 + ∑ m ∈ Finset.range 3, H m with hQ
  refine ⟨C * Q, fun E E' hK hK' => ?_⟩
  refine (Near.refl _).le_const_mul (gm_distE E E') (C * Q)
    ((gm_bound E E' hK hK').mono fun n hn => ?_)
  have hx := E.isSmoothExt_approx hlam n
  have hx' := E'.isSmoothExt_approx hlam n
  have h := hC S _ _ _ _ _ _ hx hx'
  simp only [gm_env E hlam, gm_env E' hlam] at h
  refine h.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  set X := E.approxX n with hX
  set X' := E'.approxX n with hX'
  set D := distE X X' with hD
  have hDφ : distDφ X X' ≤ D := by
    rw [hD]
    unfold distE
    exact le_self_add.trans (le_self_add.trans le_self_add)
  have hDG : distG X X' ≤ D := by
    rw [hD]
    unfold distE
    exact le_add_self.trans (le_self_add.trans le_self_add)
  have hDA : distA X X' ≤ D := by
    rw [hD]
    unfold distE
    exact le_add_self.trans le_self_add
  have hDA' : distDφ X X' + distA X X' ≤ D := by
    rw [hD]
    unfold distE
    exact (add_le_add le_self_add le_rfl).trans le_self_add
  have hF : eLpNorm (fun x => X.F x - X'.F x) 2 volume ≤ D := (eLpNorm_F_sub_le X X').trans hDA
  have hdG : ∑ j, eLpNorm (fun x => X.dG j x - X'.dG j x) 2 volume ≤ D :=
    le_add_self.trans hDG
  have hch : eLpNorm (fun x => (1 - ‖X.φ x‖ ^ 2) - (1 - ‖X'.φ x‖ ^ 2)) 2 volume ≤ 4 * D := by
    have e : (fun x => (1 - ‖X.φ x‖ ^ 2) - (1 - ‖X'.φ x‖ ^ 2)) =
        (2 : ℝ) • ((fun x => X.G x - X'.G x) + fun x => X.F x - X'.F x) := by
      funext x
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, FEConfig.G, gaussTension]
      ring
    rw [e, eLpNorm_const_smul, show ‖(2 : ℝ)‖ₑ = 2 by
      rw [← ofReal_norm, Real.norm_ofNat, ENNReal.ofReal_ofNat]]
    have h4 : (4 : ℝ≥0∞) * D = 2 * (D + D) := by ring
    rw [h4]
    refine mul_le_mul_right ((eLpNorm_add_le one_le_two).trans (add_le_add ?_ hF)) _
    exact le_self_add.trans hDG
  have hheat : ∀ m, supNorm (Ioc 0 S) (parNormDiff (E.approxB n) (E'.approxB n) (-(1 / 2)) (m + 1)
        2 (E.approxψ n) (E'.approxψ n)) +
      scaleNorm (Ioo 0 S) 2 (parNormDiff (E.approxB n) (E'.approxB n) (-(1 / 2)) (m + 2) 2
        (E.approxψ n) (E'.approxψ n)) ≤ H m * D := fun m =>
    (hH m _ _ _ _ _ _ hx hx' hn).trans (mul_le_mul_right hDA' _)
  have hjet : Magnetic.jetDiff (E.approxB n) (E'.approxB n) 1 2 (E.approxψ n) (E'.approxψ n) S ≤
      H 0 * D := by
    refine le_trans ?_ (le_self_add.trans (hheat 0))
    have hS := E.approx_pos hlam
    refine le_trans (le_of_eq ?_) (le_supNorm (s := S) ⟨hS, le_rfl⟩)
    have e : (-(1 / 2) : ℝ) + ((0 + 1 : ℕ) : ℝ) / 2 = 0 := by norm_num
    unfold parNormDiff Magnetic.jetDiff
    rw [e, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hsc : ∑ m ∈ Finset.range 3, scaleNorm (Ioo 0 S) 2 (parNormDiff (E.approxB n) (E'.approxB n)
      (-(1 / 2)) (m + 2) 2 (E.approxψ n) (E'.approxψ n)) ≤
        ((∑ m ∈ Finset.range 3, H m : ℝ≥0) : ℝ≥0∞) * D := by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ => le_add_self.trans (hheat m)
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hF hch) hDφ) hdG) hjet)
    hsc).trans_eq ?_
  rw [hQ]
  push_cast
  ring

end Magnetic
