module

public import css_gwp.Magnetic.HeatEquation.Homogeneous
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From the trace to the weak formulation up to the initial time

A solution of `(∂_s - Δ)Φ = N` in the sense of distributions on the open slab `(0, S) × ℝ²` which
attains `Φ₀` in `L¹_loc` as `s → 0⁺` is a distributional solution up to `s = 0` with data `Φ₀`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

/-- The step in heat time, `0` for `s ≤ 1/(n+1)` and `1` for `s ≥ 2/(n+1)`. -/
private noncomputable def timeStep (n : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((n + 1) * s - 1)

private lemma contDiff_timeStep (n : ℕ) : ContDiff ℝ ∞ (timeStep n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma timeStep_zero {n : ℕ} {s : ℝ} (h : (n + 1) * s ≤ 1) : timeStep n s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [h])

private lemma timeStep_one {n : ℕ} {s : ℝ} (h : 2 ≤ (n + 1) * s) : timeStep n s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

private lemma norm_timeStep_le (n : ℕ) (s : ℝ) : ‖timeStep n s‖ ≤ 1 := by
  rw [Real.norm_of_nonneg]
  · exact Real.smoothTransition.le_one _
  · exact Real.smoothTransition.nonneg _

private lemma monotone_timeStep (n : ℕ) : Monotone (timeStep n) := fun a b h =>
  Real.smoothTransition.monotone (by
    have : (0 : ℝ) ≤ n + 1 := by positivity
    linarith only [mul_le_mul_of_nonneg_left h this])

private lemma continuous_deriv_timeStep (n : ℕ) : Continuous (deriv (timeStep n)) :=
  (contDiff_timeStep n).continuous_deriv (by simp)

private lemma deriv_timeStep_nonneg (n : ℕ) (s : ℝ) : 0 ≤ deriv (timeStep n) s :=
  (monotone_timeStep n).deriv_nonneg

private lemma deriv_timeStep_eq_zero {n : ℕ} {s : ℝ} (h : 2 < (n + 1) * s) :
    deriv (timeStep n) s = 0 := by
  have h1 : timeStep n =ᶠ[𝓝 s] fun _ => 1 := by
    have h2 : ∀ᶠ t in 𝓝 s, 2 < ((n : ℝ) + 1) * t :=
      (continuous_const.mul continuous_id).continuousAt.eventually_const_lt h
    exact h2.mono fun t ht => timeStep_one ht.le
  rw [h1.deriv_eq, deriv_const]

private lemma exists_norm_deriv_timeStep_le (n : ℕ) (S : ℝ) :
    ∃ B : ℝ, ∀ s ∈ Ioo 0 S, ‖deriv (timeStep n) s‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S)).exists_bound_of_continuousOn
    (continuous_deriv_timeStep n).continuousOn
  exact ⟨B, fun s hs => hB s (Ioo_subset_Icc_self hs)⟩

private lemma integral_deriv_timeStep {n : ℕ} {S : ℝ} (hS : 0 < S) (h : 2 ≤ (n + 1) * S) :
    ∫ s in Ioo 0 S, deriv (timeStep n) s = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hS.le,
    intervalIntegral.integral_deriv_eq_sub
      (fun s _ => (contDiff_timeStep n).differentiable (by simp) s)
      ((continuous_deriv_timeStep n).intervalIntegrable _ _),
    timeStep_one h, timeStep_zero (by simp), sub_zero]

/-- `(-∂_s - Δ)(θ η) = θ (-∂_s - Δ)η - θ' η` for `θ` depending only on heat time. -/
private lemma bwdHeatOp_timeStep_mul {η : HPlane → ℝ} (hη : ContDiff ℝ ∞ η) (n : ℕ)
    (z : HPlane) : bwdHeatOp (fun w => timeStep n w.1 * η w) z =
      timeStep n z.1 * bwdHeatOp η z - deriv (timeStep n) z.1 * η z := by
  have hd : ∀ w : HPlane, HasFDerivAt (fun w : HPlane => timeStep n w.1)
      (deriv (timeStep n) w.1 • ContinuousLinearMap.fst ℝ ℝ Plane) w := fun w =>
    (((contDiff_timeStep n).differentiable (by simp) w.1).hasDerivAt).comp_hasFDerivAt w
      hasFDerivAt_fst
  have hη' : Differentiable ℝ η := hη.differentiable (by simp)
  have h1 : ∀ (w v : HPlane), fderiv ℝ (fun w => timeStep n w.1 * η w) w v =
      timeStep n w.1 * fderiv ℝ η w v + η w * (deriv (timeStep n) w.1 * v.1) := by
    intro w v
    rw [((hd w).fun_mul (hη' w).hasFDerivAt).fderiv]
    simp
  have h2 : ∀ j : Fin 2, fderiv ℝ (fun y => fderiv ℝ (fun w => timeStep n w.1 * η w) y (ex j)) z
      (ex j) = timeStep n z.1 * fderiv ℝ (fun y => fderiv ℝ η y (ex j)) z (ex j) := by
    intro j
    have e1 : (fun y => fderiv ℝ (fun w => timeStep n w.1 * η w) y (ex j))
        = fun y => timeStep n y.1 * fderiv ℝ η y (ex j) := by
      funext y
      rw [h1]
      simp [ex]
    have h3 : DifferentiableAt ℝ (fun y => fderiv ℝ η y (ex j)) z :=
      (((hη.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
        (by simp)) z
    rw [e1, ((hd z).fun_mul h3.hasFDerivAt).fderiv]
    simp [ex]
  unfold bwdHeatOp lap
  rw [h1]
  simp only [h2, ← Finset.mul_sum, es]
  ring

/-- A test function supported before the time `S`, times a function locally integrable up to
`s = 0`, is integrable on the slab. -/
theorem integrableOn_smul_of_locIntegrableToZero {S : ℝ} (hS : 0 < S) {U : HPlane → ℂ}
    (hU : LocIntegrableToZero S U) {κ : HPlane → ℝ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) (hκS : tsupport κ ⊆ Iio S ×ˢ univ) :
    IntegrableOn (fun z => κ z • U z) (slab S) := by
  obtain ⟨T, hTS, hT⟩ : ∃ T < S, ∀ z ∈ tsupport κ, z.1 < T := by
    rcases (tsupport κ).eq_empty_or_nonempty with h | h
    · exact ⟨0, hS, by simp [h]⟩
    obtain ⟨z0, hz0, hmax⟩ := hκc.isCompact.exists_isMaxOn h continuous_fst.continuousOn
    have h0 : z0.1 < S := (hκS hz0).1
    refine ⟨(z0.1 + S) / 2, by linarith only [h0], fun z hz => ?_⟩
    have h1 : z.1 ≤ z0.1 := hmax hz
    linarith only [h0, h1]
  obtain ⟨ρ, hρ⟩ := hκc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hκ.bounded_above_of_compact_support hκc
  have h1 : IntegrableOn (fun z => κ z • U z) (Ioo 0 T ×ˢ Metric.closedBall 0 ρ) :=
    (hU T hTS _ (isCompact_closedBall _ _)).integrable.bdd_smul B hκ.aestronglyMeasurable
      (ae_of_all _ hB)
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioo.prod MeasurableSet.univ) fun z hz => ?_
  have h2 : z ∉ tsupport κ := fun h => by
    have h3 := hρ h
    rw [mem_closedBall_zero_iff] at h3
    exact hz.2 ⟨⟨hz.1.1.1, hT z h⟩, mem_closedBall_zero_iff.2 ((norm_snd_le z).trans h3)⟩
  rw [image_eq_zero_of_notMem_tsupport h2, zero_smul]

/-- The trace in `L¹_loc` and local integrability in the open slab give local integrability up to
`s = 0`. -/
private lemma locIntegrableToZero_of_hasTrace {S : ℝ} (hS : 0 < S) {Φ₀ : Plane → ℂ}
    {Φ : HPlane → ℂ} (h₀ : LocallyIntegrable Φ₀) (hΦ : LocallyIntegrableOn Φ (slab S))
    (htr : HasTrace 1 Φ Φ₀) : LocIntegrableToZero S Φ := by
  intro T hT K hK
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => Φ (s, x) - Φ₀ x) 1 (volume.restrict K) ≤ 1 ∧ s < S :=
    ((htr K hK).eventually_le_const zero_lt_one).and
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hS))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hδ0 : (0 : ℝ) < δ := hδ
  have hδS : δ ≤ S := by
    by_contra h
    have h1 := (hsub (show (S + 0) ∈ Ioo 0 δ from
      ⟨by linarith only [hS], by linarith only [not_le.1 h]⟩)).2
    linarith only [h1]
  have h1 : IntegrableOn Φ (Ioo 0 δ ×ˢ K) := by
    have hss : Ioo 0 δ ×ˢ K ⊆ slab S := prod_mono (Ioo_subset_Ioo_right hδS) (subset_univ _)
    have hm : AEStronglyMeasurable Φ (volume.restrict (Ioo 0 δ ×ˢ K)) :=
      hΦ.aestronglyMeasurable.mono_set hss
    refine ⟨hm, ?_⟩
    unfold HasFiniteIntegral
    have hm' := hm.eNorm
    rw [volume_restrict_prod] at hm' ⊢
    rw [lintegral_prod _ hm']
    have h₀m : AEMeasurable (fun x => ‖Φ₀ x‖ₑ) (volume.restrict K) :=
      h₀.aestronglyMeasurable.eNorm.restrict
    have h₀fin : ∫⁻ x in K, ‖Φ₀ x‖ₑ < ⊤ := (h₀.integrableOn_isCompact hK).hasFiniteIntegral
    have h2 : ∀ s ∈ Ioo 0 δ, ∫⁻ x in K, ‖Φ (s, x)‖ₑ ≤ 1 + ∫⁻ x in K, ‖Φ₀ x‖ₑ := by
      intro s hs
      have h3 := (hsub hs).1
      have h4 : AEStronglyMeasurable (fun x => Φ (s, x) - Φ₀ x) (volume.restrict K) :=
        (show MemLp (fun x => Φ (s, x) - Φ₀ x) 1 (volume.restrict K) from
          (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (h3.trans_lt ENNReal.one_lt_top)).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm h4] at h3
      refine (lintegral_mono fun x => ?_).trans
        ((lintegral_add_right' (fun x => ‖Φ (s, x) - Φ₀ x‖ₑ) h₀m).le.trans
          (add_le_add h3 le_rfl))
      calc ‖Φ (s, x)‖ₑ = ‖(Φ (s, x) - Φ₀ x) + Φ₀ x‖ₑ := by rw [sub_add_cancel]
        _ ≤ _ := eNorm_add_le _ _
    refine (setLIntegral_mono measurable_const h2).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h₀fin⟩)
      measure_Ioo_lt_top
  have h2 : IntegrableOn Φ (Icc (δ / 2) T ×ˢ K) :=
    hΦ.integrableOn_compact_subset (prod_mono (fun s hs =>
      ⟨(half_pos hδ0).trans_le hs.1, hs.2.trans_lt hT⟩) (subset_univ _))
      (isCompact_Icc.prod hK)
  refine (h1.union h2).mono_set fun z hz => ?_
  rcases lt_or_ge z.1 δ with h | h
  · exact Or.inl ⟨⟨hz.1.1, h⟩, hz.2⟩
  · exact Or.inr ⟨⟨by linarith only [h, hδ0], hz.1.2.le⟩, hz.2⟩

/-- The pairing of `Φ(s)` with `η(s)` tends to the pairing of the data with `η(0)`. -/
private lemma tendsto_integral_smul_of_hasTrace {Φ₀ : Plane → ℂ} {Φ : HPlane → ℂ}
    (h₀ : LocallyIntegrable Φ₀) (htr : HasTrace 1 Φ Φ₀) {η : HPlane → ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) :
    Tendsto (fun s => ∫ x, η (s, x) • Φ (s, x)) (𝓝[>] 0) (𝓝 (∫ x, η (0, x) • Φ₀ x)) := by
  obtain ⟨ρ, hρ⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hη.bounded_above_of_compact_support hηc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set K : Set Plane := Metric.closedBall 0 ρ with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hz : ∀ (s : ℝ) (x : Plane), x ∉ K → η (s, x) = 0 := fun s x hx => by
    refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
    have h1 := hρ h
    rw [mem_closedBall_zero_iff] at h1
    exact mem_closedBall_zero_iff.2 ((norm_snd_le (s, x)).trans h1)
  have h₀K : IntegrableOn Φ₀ K := h₀.integrableOn_isCompact hK
  have hηs : ∀ s : ℝ, Continuous fun x : Plane => η (s, x) := fun s =>
    hη.comp (continuous_const.prodMk continuous_id)
  have hi0 : ∀ s : ℝ, IntegrableOn (fun x => η (s, x) • Φ₀ x) K := fun s =>
    h₀K.integrable.bdd_smul B (hηs s).aestronglyMeasurable (ae_of_all _ fun x => hB _)
  have h1 : Tendsto (fun s => ∫ x in K, η (s, x) • Φ₀ x) (𝓝[>] 0)
      (𝓝 (∫ x in K, η (0, x) • Φ₀ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => B * ‖Φ₀ x‖)
      (Eventually.of_forall fun s => (hi0 s).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun x => ?_) (h₀K.norm.const_mul B)
      (ae_of_all _ fun x => ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    · have h2 : Continuous fun s : ℝ => η (s, x) := hη.comp (continuous_id.prodMk continuous_const)
      exact ((h2.tendsto 0).mono_left nhdsWithin_le_nhds).smul_const _
  have h2 : Tendsto (fun s => ∫ x in K, η (s, x) • (Φ (s, x) - Φ₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun s : ℝ => B * (eLpNorm (fun x => Φ (s, x) - Φ₀ x) 1
        (volume.restrict K)).toReal) (𝓝[>] 0) (𝓝 0) := by
      have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (htr K hK)).const_mul B
      rwa [ENNReal.toReal_zero, mul_zero] at h
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [(htr K hK).eventually_le_const zero_lt_one] with s hs
    have h4 : MemLp (fun x => Φ (s, x) - Φ₀ x) 1 (volume.restrict K) :=
      (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (hs.trans_lt ENNReal.one_lt_top)
    have h5 : Integrable (fun x => Φ (s, x) - Φ₀ x) (volume.restrict K) :=
      memLp_one_iff_integrable.1 h4
    rw [eLpNorm_one_eq_lintegral_eNorm h4.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm h4.aestronglyMeasurable, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (h5.norm.const_mul B) (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have h12 := h2.add h1
  rw [zero_add, setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (f := fun x => η (0, x) • Φ₀ x) (fun x hx => by rw [hz 0 x hx, zero_smul])] at h12
  refine h12.congr' ?_
  filter_upwards [(htr K hK).eventually_le_const zero_lt_one] with s hs
  have h4 : Integrable (fun x => Φ (s, x) - Φ₀ x) (volume.restrict K) :=
    memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (hs.trans_lt ENNReal.one_lt_top))
  have h5 : IntegrableOn (fun x => η (s, x) • (Φ (s, x) - Φ₀ x)) K :=
    h4.bdd_smul B (hηs s).aestronglyMeasurable (ae_of_all _ fun x => hB _)
  rw [← integral_add h5 (hi0 s), ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := K) (f := fun x => η (s, x) • Φ (s, x)) (fun x hx => by rw [hz s x hx, zero_smul])]
  simp only [← smul_add, sub_add_cancel]

/-- The derivatives of the time steps form an approximate identity at `s = 0⁺`. -/
private lemma tendsto_integral_deriv_timeStep_smul {S : ℝ} (hS : 0 < S) {g : ℝ → ℂ} {L : ℂ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 L))
    (hi : ∀ n, IntegrableOn (fun s => deriv (timeStep n) s • g s) (Ioo 0 S)) :
    Tendsto (fun n => ∫ s in Ioo 0 S, deriv (timeStep n) s • g s) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (g s) L ≤ ε / 2 :=
    (Metric.tendsto_nhds.1 hg (ε / 2) (half_pos hε)).mono fun s hs => hs.le
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hδ0 : (0 : ℝ) < δ := hδ
  obtain ⟨n0, hn0⟩ := exists_nat_gt (2 / min δ S)
  refine ⟨n0, fun n hn => ?_⟩
  have hmin : 0 < min δ S := lt_min hδ0 hS
  have h2 : 2 < ((n : ℝ) + 1) * min δ S := by
    rw [div_lt_iff₀ hmin] at hn0
    refine hn0.trans_le (mul_le_mul_of_nonneg_right ?_ hmin.le)
    have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [this]
  have hn1 : (0 : ℝ) ≤ n + 1 := by positivity
  have h1 := integral_deriv_timeStep (n := n) hS
    (h2.le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hn1))
  have hd : IntegrableOn (deriv (timeStep n)) (Ioo 0 S) :=
    ((continuous_deriv_timeStep n).integrableOn_Icc (a := 0) (b := S)).mono_set
      Ioo_subset_Icc_self
  have hL : ∫ s in Ioo 0 S, deriv (timeStep n) s • L = L := by
    rw [integral_smul_const, h1, one_smul]
  have h3 : ‖(∫ s in Ioo 0 S, deriv (timeStep n) s • g s) - L‖ ≤
      ∫ s in Ioo 0 S, ε / 2 * deriv (timeStep n) s := by
    conv_lhs => arg 1; arg 2; rw [← hL]
    rw [← integral_sub (hi n) (hd.smul_const L)]
    refine norm_integral_le_of_norm_le (hd.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (deriv_timeStep_nonneg n s), mul_comm]
    by_cases hsd : s < δ
    · refine mul_le_mul_of_nonneg_right ?_ (deriv_timeStep_nonneg n s)
      rw [← dist_eq_norm]
      exact hsub ⟨hs.1, hsd⟩
    · rw [deriv_timeStep_eq_zero, mul_zero, mul_zero]
      exact h2.trans_le (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (not_lt.1 hsd)) hn1)
  rw [integral_const_mul, h1, mul_one] at h3
  rw [dist_eq_norm]
  linarith only [h3, hε]

/-- **The trace gives the weak formulation up to `s = 0`**: a distributional solution on the open
slab, with forcing in `L¹_loc([0, S) × ℝ²)`, which attains `Φ₀` in `L¹_loc` is a solution of the
heat equation with data `Φ₀`. -/
theorem isHeatSolution_of_hasTrace {S : ℝ} {Φ₀ : Plane → ℂ} {N Φ : HPlane → ℂ}
    (h₀ : LocallyIntegrable Φ₀) (hN : LocIntegrableToZero S N)
    (hΦ : LocallyIntegrableOn Φ (slab S))
    (heq : ∀ η : HPlane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ slab S →
      ∫ z in slab S, (-fderiv ℝ η z es - lap ex η z) • Φ z = ∫ z in slab S, η z • N z)
    (htr : HasTrace 1 Φ Φ₀) : IsHeatSolution S Φ₀ N Φ := by
  have hslab : MeasurableSet (slab S) := measurableSet_Ioo.prod MeasurableSet.univ
  rcases le_or_gt S 0 with hS | hS
  · have h0 : slab S = ∅ := by
      rw [slab, Ioo_eq_empty (not_lt.2 hS), empty_prod]
    have hvac : LocIntegrableToZero S Φ := fun T hT K _ => by
      rw [Ioo_eq_empty (not_lt.2 (hT.le.trans hS)), empty_prod]
      exact integrableOn_empty
    refine ⟨h₀, hN, hvac, fun η _ _ hηS => ?_⟩
    have h1 : ∀ x : Plane, η (0, x) = 0 := fun x =>
      image_eq_zero_of_notMem_tsupport fun h => not_lt.2 hS (hηS h).1
    simp only [h0, Measure.restrict_empty, integral_zero_measure, h1, zero_smul, integral_zero,
      add_zero]
  have hsol := locIntegrableToZero_of_hasTrace hS h₀ hΦ htr
  refine ⟨h₀, hN, hsol, fun η hη hηc hηS => ?_⟩
  change ∫ z in slab S, bwdHeatOp η z • Φ z = _
  have hκ := continuous_bwdHeatOp hη
  have hκc : HasCompactSupport (bwdHeatOp η) :=
    HasCompactSupport.intro hηc fun z hz => bwdHeatOp_eq_zero hz
  have hκS : tsupport (bwdHeatOp η) ⊆ Iio S ×ˢ univ :=
    (closure_minimal (fun z hz => by
      by_contra h
      exact hz (bwdHeatOp_eq_zero h)) (isClosed_tsupport η)).trans hηS
  have hA := integrableOn_smul_of_locIntegrableToZero hS hsol hκ hκc hκS
  have hC := integrableOn_smul_of_locIntegrableToZero hS hsol hη.continuous hηc hηS
  have hD := integrableOn_smul_of_locIntegrableToZero hS hN hη.continuous hηc hηS
  have hθm : ∀ n, AEStronglyMeasurable (fun z : HPlane => timeStep n z.1)
      (volume.restrict (slab S)) := fun n =>
    ((contDiff_timeStep n).continuous.comp continuous_fst).aestronglyMeasurable
  have hlim : ∀ F : HPlane → ℂ, IntegrableOn F (slab S) →
      Tendsto (fun n => ∫ z in slab S, timeStep n z.1 • F z) atTop (𝓝 (∫ z in slab S, F z)) := by
    intro F hF
    refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖)
      (fun n => (hθm n).smul hF.aestronglyMeasurable) hF.norm (fun n => ae_of_all _ fun z => ?_) ?_
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_timeStep_le _ _)
    filter_upwards [ae_restrict_mem hslab] with z hz
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n0, hn0⟩ := exists_nat_gt (2 / z.1)
    filter_upwards [eventually_ge_atTop n0] with n hn
    rw [timeStep_one, one_smul]
    rw [div_lt_iff₀ hz.1.1] at hn0
    refine hn0.le.trans (mul_le_mul_of_nonneg_right ?_ hz.1.1.le)
    have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [this]
  have hE : ∀ n, IntegrableOn (fun z => deriv (timeStep n) z.1 • (η z • Φ z)) (slab S) := by
    intro n
    obtain ⟨B, hB⟩ := exists_norm_deriv_timeStep_le n S
    exact hC.integrable.bdd_smul B
      ((continuous_deriv_timeStep n).comp continuous_fst).aestronglyMeasurable
      ((ae_restrict_mem hslab).mono fun z hz => hB _ hz.1)
  have hfub : ∀ n, ∫ z in slab S, deriv (timeStep n) z.1 • (η z • Φ z) =
      ∫ s in Ioo 0 S, deriv (timeStep n) s • ∫ x, η (s, x) • Φ (s, x) := by
    intro n
    have h := hE n
    rw [IntegrableOn, slab, volume_restrict_prod_univ] at h
    rw [slab, volume_restrict_prod_univ, integral_prod _ h]
    exact integral_congr_ae (ae_of_all _ fun s => by exact integral_smul (deriv (timeStep n) s) (fun x : Plane => η (s, x) • Φ (s, x)))
  have hi : ∀ n, IntegrableOn (fun s => deriv (timeStep n) s • ∫ x, η (s, x) • Φ (s, x))
      (Ioo 0 S) := by
    intro n
    have h := hE n
    rw [IntegrableOn, slab, volume_restrict_prod_univ] at h
    exact h.integral_prod_left.congr (ae_of_all _ fun s => by exact integral_smul (deriv (timeStep n) s) (fun x : Plane => η (s, x) • Φ (s, x)))
  have hlimE := tendsto_integral_deriv_timeStep_smul hS
    (tendsto_integral_smul_of_hasTrace h₀ htr hη.continuous hηc) hi
  have hn : ∀ n : ℕ, (∫ z in slab S, timeStep n z.1 • (bwdHeatOp η z • Φ z)) -
      (∫ s in Ioo 0 S, deriv (timeStep n) s • ∫ x, η (s, x) • Φ (s, x)) =
      ∫ z in slab S, timeStep n z.1 • (η z • N z) := by
    intro n
    set ηn : HPlane → ℝ := fun w => timeStep n w.1 * η w with hηn
    have h1 : ContDiff ℝ ∞ ηn := ((contDiff_timeStep n).comp contDiff_fst).mul hη
    have h2 : HasCompactSupport ηn := hηc.mul_left
    have h3 : tsupport ηn ⊆ slab S := by
      intro z hz
      have h4 : z ∈ tsupport η := tsupport_mul_subset_right hz
      have h5 : tsupport ηn ⊆ {w : HPlane | 1 ≤ ((n : ℝ) + 1) * w.1} := by
        refine closure_minimal (fun w hw => ?_)
          (isClosed_le continuous_const (continuous_const.mul continuous_fst))
        by_contra h
        have h6 : timeStep n w.1 = 0 := timeStep_zero (le_of_lt (not_le.1 h))
        exact hw (by simp only [hηn, h6, zero_mul])
      have h6 : 1 ≤ ((n : ℝ) + 1) * z.1 := h5 hz
      have h7 : 0 < z.1 := pos_of_mul_pos_right (zero_lt_one.trans_le h6) (by positivity)
      exact ⟨⟨h7, (hηS h4).1⟩, mem_univ _⟩
    have h4 := heq ηn h1 h2 h3
    change ∫ z in slab S, bwdHeatOp ηn z • Φ z = _ at h4
    have e1 : ∀ z, bwdHeatOp ηn z • Φ z = timeStep n z.1 • (bwdHeatOp η z • Φ z) -
        deriv (timeStep n) z.1 • (η z • Φ z) := fun z => by
      rw [hηn, bwdHeatOp_timeStep_mul hη, sub_smul, mul_smul, mul_smul]
    have e2 : ∀ z, ηn z • N z = timeStep n z.1 • (η z • N z) := fun z => mul_smul _ _ _
    simp only [e1, e2] at h4
    have hA' : IntegrableOn (fun z => timeStep n z.1 • (bwdHeatOp η z • Φ z)) (slab S) :=
      hA.integrable.bdd_smul 1 (hθm n) (ae_of_all _ fun z => norm_timeStep_le _ _)
    rwa [integral_sub hA' (hE n), hfub] at h4
  have h1 := (hlim _ hA).sub hlimE
  have h2 := tendsto_nhds_unique (h1.congr hn) (hlim _ hD)
  rw [← h2]
  abel

end Magnetic
