module

public import css_gwp.Difference.RoughEstimate.Average
public import css_gwp.Difference.WeakEnergy.Continuity
public import css_gwp.Difference.Defs

/-!
# Cut-offs and continuity in time, for the uniqueness theorem

* `exists_wideCutoff`: a cut-off `η` with `|∇η| ≤ δ`, equal to `1` on the ball of radius
  `1/δ - 1` and vanishing outside the ball of radius `4/δ`.
* `exists_energy_le`: a solution on `[0, T]` is bounded in the energy class.
* `continuousOn_cutSq`: the localised distance of two solutions is continuous in time.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff Convolution

public noncomputable section

namespace Magnetic.RoughC

/-- A smooth cut-off with gradient at most `δ`. -/
lemma exists_wideCutoff {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ η : Plane → ℝ,
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x, ‖fderiv ℝ η x‖ ≤ δ) ∧ (∀ x, 4 / δ ≤ ‖x‖ → η x = 0) ∧
      ∀ x, ‖x‖ ≤ 1 / δ - 1 → η x = 1 := by
  set ℓ : Plane → ℝ := fun x => max 0 (min 1 (2 - δ * ‖x‖)) with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  have hℓ0 : ∀ x, 0 ≤ ℓ x := fun x => le_max_left _ _
  have hℓ1 : ∀ x, ℓ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hℓlip : ∀ x x', |ℓ x - ℓ x'| ≤ δ * ‖x - x'‖ := fun x x' => by
    simp only [hℓ]
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using by positivity) ?_)
    have e : 2 - δ * ‖x‖ - (2 - δ * ‖x'‖) = δ * (‖x'‖ - ‖x‖) := by ring
    rw [e, abs_mul, abs_of_pos hδ, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hδ.le
  set η : Plane → ℝ := fun x => ∫ z, rho z * ℓ (x - z) with hη
  have hint : ∀ x, Integrable fun z => rho z * ℓ (x - z) := fun x =>
    (rho_continuous.mul (hℓc.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport rho_compact.mul_right
  have hsmooth : ContDiff ℝ ∞ η :=
    rho_compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) rho_contDiff
      hℓc.locallyIntegrable (μ := volume)
  have hconst : ∀ (x : Plane) (c : ℝ), (∀ z, ‖z‖ < 1 → ℓ (x - z) = c) → η x = c := fun x c h => by
    have e : ∀ z, rho z * ℓ (x - z) = rho z * c := fun z => by
      by_cases hz : ‖z‖ < 1
      · rw [h z hz]
      · rw [rho_eq_zero (not_lt.1 hz), zero_mul, zero_mul]
    simp only [hη, e]
    rw [integral_mul_const, rho_integral, one_mul]
  have h01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x => by
    refine ⟨integral_nonneg fun z => mul_nonneg (rho_nonneg z) (hℓ0 _), ?_⟩
    refine (integral_mono (hint x) rho_integrable fun z => ?_).trans rho_integral.le
    exact mul_le_of_le_one_right (rho_nonneg z) (hℓ1 _)
  have hlip : LipschitzWith δ.toNNReal η := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [Real.coe_toNNReal _ hδ.le, Real.dist_eq, dist_eq_norm]
    have e : η x - η x' = ∫ z, rho z * (ℓ (x - z) - ℓ (x' - z)) := by
      simp only [hη, mul_sub]
      rw [integral_sub (hint x) (hint x')]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (rho_integrable.mul_const (δ * ‖x - x'‖))
      (Eventually.of_forall fun z => ?_)).trans_eq ?_
    · rw [norm_mul, Real.norm_of_nonneg (rho_nonneg z), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((hℓlip _ _).trans_eq ?_) (rho_nonneg z)
      rw [sub_sub_sub_cancel_right]
    · rw [integral_mul_const, rho_integral, one_mul]
  have h1δ : 1 ≤ 1 / δ := (one_le_div hδ).2 hδ1
  have hzero : ∀ x, 4 / δ ≤ ‖x‖ → η x = 0 := fun x hx => by
    refine hconst x 0 fun z hz => ?_
    have h1 : 2 / δ ≤ ‖x - z‖ := by
      have h2 := norm_sub_norm_le x z
      have h3 : 4 / δ = 2 / δ + 2 * (1 / δ) := by ring
      linarith
    have h4 : 2 ≤ δ * ‖x - z‖ := by
      rw [div_le_iff₀ hδ] at h1
      linarith
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  refine ⟨η, hsmooth, ?_, h01, fun x => ?_, hzero, fun x hx => hconst x 1 fun z hz => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (4 / δ)) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact hzero x hx.le
  · have h := norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
    rwa [Real.coe_toNNReal _ hδ.le] at h
  · have h1 : ‖x - z‖ ≤ 1 / δ := by
      have := norm_sub_le x z
      linarith
    have h2 : δ * ‖x - z‖ ≤ 1 := by
      rw [le_div_iff₀ hδ] at h1
      linarith
    have h3 : min 1 (2 - δ * ‖x - z‖) = 1 := min_eq_left (by linarith)
    simp only [hℓ, h3]
    exact max_eq_right zero_le_one

/-- Norms converge if the differences converge to zero. -/
lemma tendsto_toReal_norm {α ι F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {l : Filter ι} {G : ι → α → F} {G0 : α → F}
    (hG : ∀ᶠ i in l, MemLp (G i) p μ) (hG0 : MemLp G0 p μ)
    (h : Tendsto (fun i => eLpNorm (fun x => G i x - G0 x) p μ) l (𝓝 0)) :
    Tendsto (fun i => (eLpNorm (G i) p μ).toReal) l (𝓝 (eLpNorm G0 p μ).toReal) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h0
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (hG.mono fun i hi => ?_) h0
  have hd : MemLp (fun x => G i x - G0 x) p μ := hi.sub hG0
  have h1 : eLpNorm (G i) p μ ≤ eLpNorm G0 p μ + eLpNorm (fun x => G i x - G0 x) p μ := by
    have e : G i = G0 + fun x => G i x - G0 x := by
      funext x
      simp
    conv_lhs => rw [e]
    exact eLpNorm_add_le hp
  have h2 : eLpNorm G0 p μ ≤ eLpNorm (G i) p μ + eLpNorm (fun x => G i x - G0 x) p μ := by
    have e : G0 = G i - fun x => G i x - G0 x := by
      funext x
      simp
    conv_lhs => rw [e]
    exact eLpNorm_sub_le hp
  have h1' := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨hG0.eLpNorm_lt_top.ne, hd.eLpNorm_lt_top.ne⟩) h1
  have h2' := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨hi.eLpNorm_lt_top.ne, hd.eLpNorm_lt_top.ne⟩) h2
  rw [ENNReal.toReal_add hG0.eLpNorm_lt_top.ne hd.eLpNorm_lt_top.ne] at h1'
  rw [ENNReal.toReal_add hi.eLpNorm_lt_top.ne hd.eLpNorm_lt_top.ne] at h2'
  rw [Function.comp_apply, Real.dist_eq, abs_le]
  constructor <;> linarith

/-- The norm of a continuous family is continuous. -/
lemma continuousOn_toReal_norm {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {s : Set ℝ} {X : ℝ → FEConfig} (G : FEConfig → Plane → F)
    (hG : ∀ Z, MemLp (G Z) p volume)
    (h : ∀ t ∈ s, Tendsto (fun r => eLpNorm (fun x => G (X r) x - G (X t) x) p volume)
      (𝓝[s] t) (𝓝 0)) :
    ContinuousOn (fun r => (eLpNorm (G (X r)) p volume).toReal) s := fun t ht =>
  tendsto_toReal_norm hp (Eventually.of_forall fun _ => hG _) (hG _) (h t ht)

/-- A solution on `[0, T]` is bounded in the energy class. -/
lemma exists_energy_le {T : ℝ} (hT : 0 ≤ T) {X : ℝ → FEConfig} (hX : ContinuousOn X (Icc 0 T)) :
    ∃ E : ℝ≥0, ∀ t ∈ Icc 0 T, (X t).higgsEnergy 1 + ∑ k, eLpNorm ((X t).a k) 4 volume +
      ∑ j, ∑ k, eLpNorm ((X t).da j k) 2 volume ≤ E := by
  have hF : ∀ Z : FEConfig, MemLp Z.F 2 volume := fun Z => (Z.memLp_da 0 1).sub (Z.memLp_da 1 0)
  have c1 : ∀ j, ContinuousOn (fun r => (eLpNorm ((X r).Dφ j) 2 volume).toReal) (Icc 0 T) :=
    fun j => continuousOn_toReal_norm one_le_two (fun Z => Z.Dφ j) (fun Z => Z.memLp_Dφ j)
      fun t ht => FEConfig.tendsto_eLpNorm_Dφ (hX t ht) j
  have c2 : ContinuousOn (fun r => (eLpNorm (X r).F 2 volume).toReal) (Icc 0 T) :=
    continuousOn_toReal_norm one_le_two FEConfig.F hF
      fun t ht => FEConfig.tendsto_eLpNorm_F (hX t ht)
  have c3 : ContinuousOn (fun r => (eLpNorm (fun x => 1 - ‖(X r).φ x‖ ^ 2) 2 volume).toReal)
      (Icc 0 T) := by
    refine continuousOn_toReal_norm one_le_two (fun Z x => 1 - ‖Z.φ x‖ ^ 2)
      (fun Z => Z.memLp_charge) fun t ht => ?_
    refine (FEConfig.tendsto_eLpNorm_normSq (hX t ht)).congr fun r => ?_
    rw [← eLpNorm_neg]
    congr 1
    funext x
    simp only [Pi.neg_apply]
    ring
  have c4 : ∀ k, ContinuousOn (fun r => (eLpNorm ((X r).a k) 4 volume).toReal) (Icc 0 T) :=
    fun k => continuousOn_toReal_norm (by norm_num) (fun Z => Z.a k) (fun Z => Z.memLp_a k)
      fun t ht => FEConfig.tendsto_eLpNorm_a (hX t ht) k
  have c5 : ∀ j k, ContinuousOn (fun r => (eLpNorm ((X r).da j k) 2 volume).toReal) (Icc 0 T) :=
    fun j k => continuousOn_toReal_norm one_le_two (fun Z => Z.da j k)
      (fun Z => Z.memLp_da j k) fun t ht => FEConfig.tendsto_eLpNorm_da (hX t ht) j k
  set N : ℝ → ℝ := fun r => (∑ j, (eLpNorm ((X r).Dφ j) 2 volume).toReal) +
    (eLpNorm (X r).F 2 volume).toReal +
    (eLpNorm (fun x => 1 - ‖(X r).φ x‖ ^ 2) 2 volume).toReal +
    (∑ k, (eLpNorm ((X r).a k) 4 volume).toReal) +
    ∑ j, ∑ k, (eLpNorm ((X r).da j k) 2 volume).toReal with hN
  have hNc : ContinuousOn N (Icc 0 T) :=
    ((((continuousOn_finsetSum _ fun j _ => c1 j).add c2).add c3).add
      (continuousOn_finsetSum _ fun k _ => c4 k)).add
      (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ => c5 j k)
  obtain ⟨tm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hNc
  set B : ℝ≥0 := (N tm).toNNReal with hB
  refine ⟨(B ^ 2 + B ^ 2 + B ^ 2 + B ^ 2) + (B + B) + (B + B + (B + B)), fun t ht => ?_⟩
  have hle : ∀ {p : ℝ≥0∞} {G : Plane → ℝ} , MemLp G p volume →
      (eLpNorm G p volume).toReal ≤ N t → eLpNorm G p volume ≤ B := fun {p G} hG h => by
    rw [← ENNReal.ofReal_toReal hG.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (h.trans (isMaxOn_iff.1 hmax t ht))
  have hleC : ∀ {G : Plane → ℂ}, MemLp G 2 volume →
      (eLpNorm G 2 volume).toReal ≤ N t → eLpNorm G 2 volume ≤ B := fun {G} hG h => by
    rw [← ENNReal.ofReal_toReal hG.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (h.trans (isMaxOn_iff.1 hmax t ht))
  have hsum : (∀ j, (eLpNorm ((X t).Dφ j) 2 volume).toReal ≤ N t) ∧
      (eLpNorm (X t).F 2 volume).toReal ≤ N t ∧
      (eLpNorm (fun x => 1 - ‖(X t).φ x‖ ^ 2) 2 volume).toReal ≤ N t ∧
      (∀ k, (eLpNorm ((X t).a k) 4 volume).toReal ≤ N t) ∧
      ∀ j k, (eLpNorm ((X t).da j k) 2 volume).toReal ≤ N t := by
    simp only [hN, Fin.sum_univ_two, Fin.forall_fin_two]
    have h0 : ∀ (G : Plane → ℝ) (p : ℝ≥0∞), 0 ≤ (eLpNorm G p volume).toReal := fun _ _ =>
      ENNReal.toReal_nonneg
    have h0C : ∀ (G : Plane → ℂ) (p : ℝ≥0∞), 0 ≤ (eLpNorm G p volume).toReal := fun _ _ =>
      ENNReal.toReal_nonneg
    have := h0C ((X t).Dφ 0) 2
    have := h0C ((X t).Dφ 1) 2
    have := h0 (X t).F 2
    have := h0 (fun x => 1 - ‖(X t).φ x‖ ^ 2) 2
    have := h0 ((X t).a 0) 4
    have := h0 ((X t).a 1) 4
    have := h0 ((X t).da 0 0) 2
    have := h0 ((X t).da 0 1) 2
    have := h0 ((X t).da 1 0) 2
    have := h0 ((X t).da 1 1) 2
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨s1, s2, s3, s4, s5⟩ := hsum
  have b1 : ∀ j, eLpNorm ((X t).Dφ j) 2 volume ≤ B := fun j => hleC ((X t).memLp_Dφ j) (s1 j)
  have b2 := hle (hF (X t)) s2
  have b3 := hle (X t).memLp_charge s3
  have b4 : ∀ k, eLpNorm ((X t).a k) 4 volume ≤ B := fun k => hle ((X t).memLp_a k) (s4 k)
  have b5 : ∀ j k, eLpNorm ((X t).da j k) 2 volume ≤ B := fun j k =>
    hle ((X t).memLp_da j k) (s5 j k)
  have hH : (X t).higgsEnergy 1 ≤ (B : ℝ≥0∞) ^ 2 + (B : ℝ≥0∞) ^ 2 + (B : ℝ≥0∞) ^ 2 +
      (B : ℝ≥0∞) ^ 2 := by
    rw [FEConfig.higgsEnergy, Fin.sum_univ_two]
    refine (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' one_le_two)).trans ?_
    refine add_le_add (add_le_add (add_le_add (pow_le_pow_left' (b1 0) 2)
      (pow_le_pow_left' (b1 1) 2)) (pow_le_pow_left' b2 2)) ?_
    exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by norm_num))).trans
      (pow_le_pow_left' b3 2)
  push_cast
  simp only [Fin.sum_univ_two]
  exact add_le_add (add_le_add hH (add_le_add (b4 0) (b4 1)))
    (add_le_add (add_le_add (b5 0 0) (b5 0 1)) (add_le_add (b5 1 0) (b5 1 1)))

/-- The integral of a square is the square of the `L²` norm. -/
lemma integral_sq_eq_norm {G : Plane → ℝ} (hG : MemLp G 2 volume) :
    ∫ x, G x ^ 2 = (eLpNorm G 2 volume).toReal ^ 2 := by
  have h1 : ∫⁻ x, ENNReal.ofReal (G x ^ 2) = eLpNorm G 2 volume ^ 2 := by
    rw [eLpNorm_two_sq hG.aestronglyMeasurable]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    (f := fun x => G x ^ 2) (hG.aestronglyMeasurable.pow 2), h1, ENNReal.toReal_pow]

/-- A cut-off times a function which is `L²` on the support is `L²`, with a bound. -/
lemma memLp_cutoff_mul {η u : Plane → ℝ} {s : Set Plane} (hs : MeasurableSet s)
    (hη : Continuous η) (h01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (h0 : ∀ x, x ∉ s → η x = 0)
    (hu : MemLp u 2 (volume.restrict s)) :
    MemLp (fun x => η x * u x) 2 volume ∧
      eLpNorm (fun x => η x * u x) 2 volume ≤ eLpNorm u 2 (volume.restrict s) := by
  have hi : MemLp (s.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 hu
  have e : (fun x => η x * u x) = fun x => η x * s.indicator u x := by
    funext x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
    · rw [h0 x hx, zero_mul, zero_mul]
  have hm : AEStronglyMeasurable (fun x => η x * u x) volume := by
    rw [e]
    exact hη.aestronglyMeasurable.fun_mul hi.aestronglyMeasurable
  have hb : ∀ x, ‖η x * u x‖ ≤ ‖s.indicator u x‖ := fun x => by
    rw [congrFun e x, norm_mul, Real.norm_of_nonneg (h01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h01 x).2
  refine ⟨hi.mono hm (Eventually.of_forall hb), ?_⟩
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  exact eLpNorm_mono hm hb

/-- `L⁴` convergence on a set of finite measure implies `L²` convergence. -/
lemma tendsto_two_of_four {ι F : Type*} [NormedAddCommGroup F] {μ : Measure Plane}
    [IsFiniteMeasure μ] {l : Filter ι} {G : ι → Plane → F}
    (hm : ∀ i, AEStronglyMeasurable (G i) μ)
    (h : Tendsto (fun i => eLpNorm (G i) 4 μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (G i) 2 μ) l (𝓝 0) := by
  set V : ℝ≥0∞ := μ univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal) with hV
  have hVt : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h2 := ENNReal.Tendsto.mul_const h (Or.inr hVt)
  rw [zero_mul] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun i => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hm i)

/-- The localised distance of two solutions is continuous in time. -/
lemma continuousOn_cutSq {T : ℝ} {X X' : ℝ → FEConfig} (hX : ContinuousOn X (Icc 0 T))
    (hX' : ContinuousOn X' (Icc 0 T)) {η : Plane → ℝ} (hη : Continuous η)
    (h01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {R : ℝ} (h0 : ∀ x, x ∉ closedBall (0 : Plane) R → η x = 0) :
    ContinuousOn (fun r => cutSq η (X r) (X' r)) (Icc 0 T) := by
  set s : Set Plane := closedBall (0 : Plane) R with hs
  have hsm : MeasurableSet s := measurableSet_closedBall
  have hsv : volume s ≠ ⊤ := measure_closedBall_lt_top.ne
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hsv
  have hφm : ∀ Z : FEConfig, AEStronglyMeasurable Z.φ volume := fun Z =>
    Z.aestronglyMeasurable_φ
  have hφ2 : ∀ Z : FEConfig, MemLp Z.φ 2 (volume.restrict s) := fun Z =>
    (Z.memLp_φ_four hsv (hφm Z)).mono_exponent (by norm_num)
  have ha2 : ∀ (Z : FEConfig) (k : Fin 2), MemLp (Z.a k) 2 (volume.restrict s) := fun Z k =>
    ((Z.memLp_a k).restrict s).mono_exponent (by norm_num)
  set w : ℝ → Plane → ℝ := fun r x => η x * ‖(X r).φ x - (X' r).φ x‖ with hw
  set B : Fin 2 → ℝ → Plane → ℝ := fun k r x => η x * ((X r).a k x - (X' r).a k x) with hB
  have hwL : ∀ r, MemLp (w r) 2 volume := fun r =>
    (memLp_cutoff_mul hsm hη h01 h0 ((hφ2 (X r)).sub (hφ2 (X' r))).norm).1
  have hBL : ∀ k r, MemLp (B k r) 2 volume := fun k r =>
    (memLp_cutoff_mul hsm hη h01 h0 ((ha2 (X r) k).sub (ha2 (X' r) k))).1
  have e : (fun r => cutSq η (X r) (X' r)) = fun r => (eLpNorm (w r) 2 volume).toReal ^ 2 +
      ((eLpNorm (B 0 r) 2 volume).toReal ^ 2 + (eLpNorm (B 1 r) 2 volume).toReal ^ 2) := by
    funext r
    rw [← integral_sq_eq_norm (hwL r), ← integral_sq_eq_norm (hBL 0 r),
      ← integral_sq_eq_norm (hBL 1 r)]
    have i0 : Integrable fun x => w r x ^ 2 := MemLp.integrable_sq (hwL r)
    have i1 : Integrable fun x => B 0 r x ^ 2 := MemLp.integrable_sq (hBL 0 r)
    have i2 : Integrable fun x => B 1 r x ^ 2 := MemLp.integrable_sq (hBL 1 r)
    have i3 : Integrable fun x => B 0 r x ^ 2 + B 1 r x ^ 2 := i1.add i2
    rw [← integral_add i1 i2, ← integral_add i0 i3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hw, hB, Fin.sum_univ_two]
    ring
  rw [e]
  intro t ht
  -- convergence of the fields
  have hφ4 : ∀ {Y : ℝ → FEConfig}, ContinuousOn Y (Icc 0 T) →
      Tendsto (fun r => eLpNorm (fun x => (Y r).φ x - (Y t).φ x) 2 (volume.restrict s))
        (𝓝[Icc 0 T] t) (𝓝 0) := fun {Y} hY =>
    tendsto_two_of_four (fun r => (hφm _).restrict.sub (hφm _).restrict)
      (FEConfig.tendsto_eLpNorm_φ (hY t ht) hsv)
  have ha4 : ∀ {Y : ℝ → FEConfig}, ContinuousOn Y (Icc 0 T) → ∀ k,
      Tendsto (fun r => eLpNorm (fun x => (Y r).a k x - (Y t).a k x) 2 (volume.restrict s))
        (𝓝[Icc 0 T] t) (𝓝 0) := fun {Y} hY k =>
    tendsto_two_of_four
      (fun r => (((Y r).memLp_a k).sub ((Y t).memLp_a k)).aestronglyMeasurable.restrict)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (FEConfig.tendsto_eLpNorm_a (hY t ht) k) (fun _ => zero_le)
        fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have key : ∀ (G : ℝ → Plane → ℝ), (∀ r, MemLp (G r) 2 volume) → ∀ b : ℝ → ℝ≥0∞,
      (∀ r, eLpNorm (fun x => G r x - G t x) 2 volume ≤ b r) →
      Tendsto b (𝓝[Icc 0 T] t) (𝓝 0) →
      Tendsto (fun r => (eLpNorm (G r) 2 volume).toReal ^ 2) (𝓝[Icc 0 T] t)
        (𝓝 ((eLpNorm (G t) 2 volume).toReal ^ 2)) := fun G hG b hb hb0 =>
    (tendsto_toReal_norm one_le_two (Eventually.of_forall hG) (hG t)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb0 (fun _ => zero_le)
        hb)).pow 2
  have hBk : ∀ k : Fin 2, Tendsto (fun r => (eLpNorm (B k r) 2 volume).toReal ^ 2)
      (𝓝[Icc 0 T] t) (𝓝 ((eLpNorm (B k t) 2 volume).toReal ^ 2)) := by
    intro k
    refine key (B k) (hBL k) (fun r =>
      eLpNorm (fun x => (X r).a k x - (X t).a k x) 2 (volume.restrict s) +
      eLpNorm (fun x => (X' r).a k x - (X' t).a k x) 2 (volume.restrict s)) (fun r => ?_)
      (by simpa using (ha4 hX k).add (ha4 hX' k))
    have h1 := (ha2 (X r) k).sub (ha2 (X t) k)
    have h2 := (ha2 (X' r) k).sub (ha2 (X' t) k)
    have hd : MemLp (fun x => ((X r).a k x - (X' r).a k x) - ((X t).a k x - (X' t).a k x)) 2
        (volume.restrict s) :=
      ((ha2 (X r) k).sub (ha2 (X' r) k)).sub ((ha2 (X t) k).sub (ha2 (X' t) k))
    have e1 : (fun x => B k r x - B k t x) =
        fun x => η x * (((X r).a k x - (X' r).a k x) - ((X t).a k x - (X' t).a k x)) := by
      funext x
      simp only [hB]
      ring
    rw [e1]
    refine (memLp_cutoff_mul hsm hη h01 h0 hd).2.trans ?_
    have e2 : (fun x => ((X r).a k x - (X' r).a k x) - ((X t).a k x - (X' t).a k x)) =
        (fun x => (X r).a k x - (X t).a k x) - fun x => (X' r).a k x - (X' t).a k x := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [e2]
    exact eLpNorm_sub_le one_le_two
  refine Tendsto.add ?_ (Tendsto.add (hBk 0) (hBk 1))
  refine key w hwL (fun r => eLpNorm (fun x => (X r).φ x - (X t).φ x) 2 (volume.restrict s) +
    eLpNorm (fun x => (X' r).φ x - (X' t).φ x) 2 (volume.restrict s)) (fun r => ?_)
    (by simpa using (hφ4 hX).add (hφ4 hX'))
  have hd : MemLp (fun x => ‖(X r).φ x - (X' r).φ x‖ - ‖(X t).φ x - (X' t).φ x‖) 2
      (volume.restrict s) :=
    ((hφ2 (X r)).sub (hφ2 (X' r))).norm.sub ((hφ2 (X t)).sub (hφ2 (X' t))).norm
  have e1 : (fun x => w r x - w t x) =
      fun x => η x * (‖(X r).φ x - (X' r).φ x‖ - ‖(X t).φ x - (X' t).φ x‖) := by
    funext x
    simp only [hw]
    ring
  rw [e1]
  refine (memLp_cutoff_mul hsm hη h01 h0 hd).2.trans ?_
  have h1 := (hφ2 (X r)).sub (hφ2 (X t))
  have h2 := (hφ2 (X' r)).sub (hφ2 (X' t))
  refine (eLpNorm_mono_real
    (g := (fun x => ‖(X r).φ x - (X t).φ x‖) + fun x => ‖(X' r).φ x - (X' t).φ x‖)
    hd.aestronglyMeasurable fun x => ?_).trans ((eLpNorm_add_le one_le_two).trans_eq ?_)
  · rw [Real.norm_eq_abs, Pi.add_apply]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show (X r).φ x - (X' r).φ x - ((X t).φ x - (X' t).φ x) =
      ((X r).φ x - (X t).φ x) - ((X' r).φ x - (X' t).φ x) by ring]
    exact norm_sub_le _ _
  · rw [eLpNorm_norm _ (by exact h1.aestronglyMeasurable),
      eLpNorm_norm _ (by exact h2.aestronglyMeasurable)]

end Magnetic.RoughC
