module

public import css_gwp.Magnetic.HelmholtzTransport.Adjoint

/-!
# `ℙ^df A_x` solves the heat equation

The divergence-free part of a solution of the abelian Yang–Mills heat flow satisfies
`(∂_s - Δ) ℙ^df A_x = 0` in the sense of distributions, in any gauge.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Pointwise

namespace Magnetic

open HelmholtzTransport

/-! ### `ℙ^df` solves the heat equation -/

section DivFree

variable {S : ℝ} {p : ℝ≥0∞} {B : ℝ → Fin 2 → Plane → ℝ} {j : Fin 2}

/-- A space-time function in `L¹_s L^p_x` is integrable on compact space boxes. -/
private lemma lintegral_box_lt_top (hp1 : 1 ≤ p)
    (hBm : AEStronglyMeasurable (fun z : HPlane => B z.1 j z.2) (volume.restrict (slab S)))
    (hBp : ∀ s ∈ Ioo 0 S, MemLp (B s j) p volume) {a b : ℝ} (ha : 0 < a) (hb : b < S)
    (hBi : ∫⁻ s in Ioo a b, eLpNorm (B s j) p volume < ⊤) {K : Set Plane} (hK : IsCompact K) :
    IntegrableOn (fun z : HPlane => B z.1 j z.2) (Ioo a b ×ˢ K) volume := by
  have hsub : Ioo a b ⊆ Ioo 0 S := Ioo_subset_Ioo ha.le hb.le
  have hm : AEStronglyMeasurable (fun z : HPlane => B z.1 j z.2)
      (volume.restrict (Ioo a b ×ˢ K)) :=
    hBm.mono_measure (Measure.restrict_mono_set volume
      (prod_mono hsub (subset_univ K)))
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hr : (volume.restrict (Ioo a b ×ˢ K) : Measure HPlane)
      = (volume.restrict (Ioo a b)).prod (volume.restrict K) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hr] at hm ⊢
  rw [lintegral_prod _ hm.eNorm]
  have hcK : volume K ^ (1 - 1 / p.toReal) ≠ ⊤ := by
    by_cases hp : p = ⊤
    · simp [hp, hK.measure_lt_top.ne]
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hK.measure_lt_top.ne
    have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
    rw [sub_nonneg, div_le_one (one_pos.trans_le hr1)]; exact hr1
  calc ∫⁻ s in Ioo a b, ∫⁻ y in K, ‖B s j y‖ₑ
      ≤ ∫⁻ s in Ioo a b, eLpNorm (B s j) p volume * volume K ^ (1 - 1 / p.toReal) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2
          (Eventually.of_forall fun s hs => ?_))
        have := lintegral_translate_le hp1 (hBp s (hsub hs)).aestronglyMeasurable K 0
        simpa only [add_zero] using this
    _ < ⊤ := by
        rw [lintegral_mul_const' _ _ hcK]
        exact ENNReal.mul_lt_top hBi hcK.lt_top

/-- Integrability of `B_j G` for `G` continuous with support in a box. -/
private lemma integrable_B_mul {a b : ℝ} {K : Set Plane}
    (hbox : IntegrableOn (fun z : HPlane => B z.1 j z.2) (Ioo a b ×ˢ K) volume)
    {G : HPlane → ℝ} (hG : Continuous G) {M : ℝ} (hM : ∀ z, ‖G z‖ ≤ M)
    (hG0 : ∀ z, z ∉ Ioo a b ×ˢ K → G z = 0) :
    Integrable (fun z : HPlane => B z.1 j z.2 * G z) volume := by
  have h1 : IntegrableOn (fun z : HPlane => B z.1 j z.2 * G z) (Ioo a b ×ˢ K) volume :=
    Integrable.mul_bdd (c := M) hbox hG.aestronglyMeasurable (Eventually.of_forall hM)
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h1
  by_contra h
  exact hz (by simp only [hG0 z h, mul_zero])

end DivFree

/-- A compact subset of the slab lies in a box strictly inside it. -/
private lemma exists_box {S : ℝ} {T : Set HPlane} (hT : IsCompact T) (hS : T ⊆ slab S) :
    ∃ a b : ℝ, 0 < a ∧ b < S ∧ T ⊆ Ioo a b ×ˢ (Prod.snd '' T) := by
  rcases T.eq_empty_or_nonempty with h | h
  · exact ⟨1, S - 1, one_pos, by linarith, by simp [h]⟩
  have hI : IsCompact (Prod.fst '' T) := hT.image continuous_fst
  obtain ⟨lo, hlo⟩ := hI.exists_isLeast (h.image _)
  obtain ⟨hi, hhi⟩ := hI.exists_isGreatest (h.image _)
  have hmem : ∀ t ∈ Prod.fst '' T, t ∈ Ioo 0 S := by
    rintro t ⟨z, hz, rfl⟩
    exact (hS hz).1
  have h1 := hmem lo hlo.1
  have h2 := hmem hi hhi.1
  refine ⟨lo / 2, (hi + S) / 2, by linarith [h1.1], by linarith [h2.2], fun z hz => ?_⟩
  have h3 := hlo.2 (mem_image_of_mem Prod.fst hz)
  have h4 := hhi.2 (mem_image_of_mem Prod.fst hz)
  exact ⟨⟨by linarith [h1.1], by linarith [h2.2]⟩, mem_image_of_mem _ hz⟩

private lemma continuous_lap_ex {Θ : HPlane → ℝ} (hΘ : ContDiff ℝ ∞ Θ) :
    Continuous (lap ex Θ) := by
  unfold lap
  exact continuous_finsetSum _ fun k _ =>
    (contDiff_dir (contDiff_dir hΘ (ex k)) (ex k)).continuous

/-- The space Laplacian of `Θ` vanishes wherever a set containing `tsupport Θ` is left. -/
private lemma lap_ex_eq_zero {Θ : HPlane → ℝ} {T : Set HPlane} (hΘT : tsupport Θ ⊆ T)
    {z : HPlane} (hz : z ∉ T) : lap ex Θ z = 0 := by
  have hz' : z ∉ tsupport Θ := fun h => hz (hΘT h)
  have h2 : ∀ k : Fin 2, fderiv ℝ (fun y => fderiv ℝ Θ y (ex k)) z = 0 := fun k =>
    fderiv_of_notMem_tsupport ℝ fun h => hz' (tsupport_fderiv_apply_subset ℝ (ex k) h)
  simp [lap, h2]

/-- `∫∫ B_j Δ_x (-∂_s - Δ) χ = 0`. -/
private lemma integral_df_lap_adjHeat {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) {p : ℝ≥0∞} (hp1 : 1 ≤ p) {B C : ℝ → Fin 2 → Plane → ℝ}
    (hH : ∀ s ∈ Ioo 0 S, IsHelmholtz p (fun j x => A (s, x) (ex j)) (B s) (C s))
    (hBm : ∀ j, AEStronglyMeasurable (fun z : HPlane => B z.1 j z.2) (volume.restrict (slab S)))
    (hBi : ∀ a b, 0 < a → b < S → ∀ j, ∫⁻ s in Ioo a b, eLpNorm (B s j) p volume < ⊤)
    (j : Fin 2) {χ : HPlane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχS : tsupport χ ⊆ slab S) : ∫ z, B z.1 j z.2 * lap ex (adjHeat χ) z = 0 := by
  set Θ := adjHeat χ with hΘdef
  have hΘ : ContDiff ℝ ∞ Θ := contDiff_adjHeat hχ
  have hΘT : tsupport Θ ⊆ tsupport χ := tsupport_adjHeat_subset
  have hΘc : HasCompactSupport Θ := hχc.of_isClosed_subset (isClosed_tsupport _) hΘT
  obtain ⟨a, b, ha, hb, hbox⟩ := exists_box hχc hχS
  set K := Prod.snd '' tsupport χ with hKdef
  have hK : IsCompact K := hχc.image continuous_snd
  have hBbox : IntegrableOn (fun z : HPlane => B z.1 j z.2) (Ioo a b ×ˢ K) volume :=
    lintegral_box_lt_top hp1 (hBm j) (fun s hs => (hH s hs).memLp_df j) ha hb (hBi a b ha hb j) hK
  -- the Laplacian of `Θ` and the dual derivative
  have hlapc : Continuous (lap ex Θ) := continuous_lap_ex hΘ
  have hlap0 : ∀ z, z ∉ tsupport χ → lap ex Θ z = 0 := fun z hz => lap_ex_eq_zero hΘT hz
  have hlapcs : HasCompactSupport (lap ex Θ) :=
    HasCompactSupport.intro hχc fun z hz => hlap0 z hz
  obtain ⟨M, hM⟩ := hlapc.bounded_above_of_compact_support hlapcs
  have hint : Integrable (fun z : HPlane => B z.1 j z.2 * lap ex Θ z) volume :=
    integrable_B_mul hBbox hlapc hM fun z hz => hlap0 z fun h => hz (hbox h)
  -- the side of the magnetic field
  set k : Fin 2 := ![1, 0] j with hk
  set σ : ℝ := ![1, -1] j with hσ
  set η : HPlane → ℝ := fun z => fderiv ℝ χ z (ex k) with hη
  have hηs : ContDiff ℝ ∞ η := contDiff_dir hχ _
  have hηc : HasCompactSupport η := hχc.fderiv_apply ℝ (ex k)
  have hηS : tsupport η ⊆ slab S := (tsupport_fderiv_apply_subset ℝ (ex k)).trans hχS
  have hzero := integral_magField_adjHeat hA hηs hηc hηS
  set G : HPlane → ℝ := fun z => σ * (magField A z * adjHeat η z) with hGdef
  have hFsm : ContDiffOn ℝ ∞ (magField A) (slab S) :=
    contDiffOn_curv (isOpen_slab S) hA.smooth (ex 0) (ex 1)
  have hGint : Integrable G volume := by
    have h := integrable_smul_of_tsupport_subset (Ω := slab S)
      (hFsm.continuousOn.locallyIntegrableOn (measurableSet_slab S))
      (contDiff_adjHeat hηs).continuous
      (hηc.of_isClosed_subset (isClosed_tsupport _) tsupport_adjHeat_subset)
      (tsupport_adjHeat_subset.trans hηS)
    refine (h.const_mul σ).congr (Eventually.of_forall fun z => ?_)
    simp only [hGdef, smul_eq_mul, mul_comm (adjHeat η z)]
  have hGtot : ∫ z, G z = 0 := by
    rw [hGdef, integral_const_mul, hzero, mul_zero]
  have hslice : ∀ s, ∫ y, B s j y * lap ex Θ (s, y) = ∫ y, G (s, y) := by
    intro s
    by_cases hs : s ∈ Ioo 0 S
    · set θ : Plane → ℝ := fun y => Θ (s, y) with hθ
      have hθs : ContDiff ℝ ∞ θ := hΘ.comp (contDiff_prodMk_right s)
      have hθc : HasCompactSupport θ :=
        HasCompactSupport.intro hK fun y hy => image_eq_zero_of_notMem_tsupport
          fun h => hy ⟨(s, y), hΘT (tsupport_comp_subset_preimage Θ
            (by fun_prop : Continuous fun y : Plane => ((s, y) : HPlane)) h), rfl⟩
      have hΘd : ∀ y, DifferentiableAt ℝ Θ (s, y) := fun y =>
        (hΘ.differentiable (by simp)).differentiableAt
      have hlapθ : ∀ y, lap ex Θ (s, y) = lap e θ y := by
        intro y
        refine Finset.sum_congr rfl fun l _ => ?_
        have : (fun y => fderiv ℝ θ y (e l)) = fun y => fderiv ℝ Θ (s, y) (ex l) :=
          funext fun y => slice_fderiv (hΘd y) l
        rw [this]
        exact (slice_fderiv (f := fun z => fderiv ℝ Θ z (ex l))
          (((contDiff_dir hΘ (ex l)).differentiable (by simp)).differentiableAt) l).symm
      have hGs : ∀ y, G (s, y) = σ * (magField A (s, y) * fderiv ℝ θ y (e k)) := by
        intro y
        simp only [hGdef]
        rw [slice_fderiv (hΘd y) k, hΘdef, fderiv_adjHeat hχ]
      simp only [hlapθ, hGs]
      rw [integral_df_lap hA hs hp1 (hH s hs) hθs hθc j, integral_const_mul]
      simp only [hk, hσ]
      fin_cases j <;> simp
    · have h1 : ∀ y, lap ex Θ (s, y) = 0 := fun y => hlap0 _ fun h => hs (hχS h).1
      have h2 : ∀ y, G (s, y) = 0 := by
        intro y
        have : adjHeat η (s, y) = 0 := adjHeat_eq_zero fun h => hs (hηS h).1
        simp [hGdef, this]
      simp [h1, h2]
  rw [Measure.volume_eq_prod] at hint hGint hGtot ⊢
  rw [integral_prod _ hint]
  simp only [hslice]
  rw [← integral_prod _ hGint, hGtot]

/-! ### The pairing with translated test functions

`P(x) = ∫∫ β(s, y) Θ(s, y + x)`, where `Θ` vanishes outside the box `(a, b) × K`. -/

/-- `P` is continuous, by dominated convergence. -/
private lemma continuous_translatePairing {β Θ : HPlane → ℝ} {a b M : ℝ} {K : Set Plane}
    (hK : IsCompact K) (hΘ : Continuous Θ) (hM : ∀ z, ‖Θ z‖ ≤ M)
    (hbox : ∀ z, Θ z ≠ 0 → z ∈ Ioo a b ×ˢ K)
    (hβ : ∀ K' : Set Plane, IsCompact K' → IntegrableOn β (Ioo a b ×ˢ K') volume) :
    Continuous fun x : Plane => ∫ z : HPlane, β z * Θ (z.1, z.2 + x) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  set K' : Set Plane := K - closedBall x0 1 with hK'def
  have hK' : IsCompact K' := by
    rw [hK'def, sub_eq_add_neg]
    exact hK.add (isCompact_closedBall x0 1).neg
  set R : Set HPlane := Ioo a b ×ˢ K'
  have hzero : ∀ x ∈ closedBall x0 1, ∀ z : HPlane, z ∉ R → Θ (z.1, z.2 + x) = 0 := by
    intro x hx z hz
    by_contra h
    obtain ⟨h1, h2⟩ := hbox _ h
    refine hz ⟨h1, ?_⟩
    have := Set.sub_mem_sub h2 hx
    rwa [add_sub_cancel_right] at this
  have hPR : ∀ x ∈ closedBall x0 1, ∫ z : HPlane, β z * Θ (z.1, z.2 + x) =
      ∫ z in R, β z * Θ (z.1, z.2 + x) := by
    intro x hx
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [hzero x hx z hz, mul_zero]
  have hcont : ContinuousAt (fun x => ∫ z in R, β z * Θ (z.1, z.2 + x)) x0 := by
    refine continuousAt_of_dominated (bound := fun z => ‖β z‖ * M)
      (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x =>
        Eventually.of_forall fun z => ?_) ((hβ K' hK').norm.mul_const M)
      (Eventually.of_forall fun z => ?_)
    · exact (hβ K' hK').aestronglyMeasurable.mul
        (hΘ.comp (by fun_prop : Continuous fun z : HPlane =>
          ((z.1, z.2 + x) : HPlane))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · exact (continuous_const.mul (hΘ.comp (by fun_prop :
        Continuous fun x : Plane => ((z.1, z.2 + x) : HPlane)))).continuousAt
  refine hcont.congr ?_
  filter_upwards [closedBall_mem_nhds x0 one_pos] with x hx using (hPR x hx).symm

/-- `|P(x)| ≤ M ∫_a^b ∫_K |b(s, w - x)| dw ds`, where `b` are the time slices of `β`. -/
private lemma eNorm_translatePairing_le {β Θ : HPlane → ℝ} {bs : ℝ → Plane → ℝ} {S a b M : ℝ}
    {K : Set Plane} (hK : IsCompact K) (hsub : Ioo a b ⊆ Ioo 0 S) (hΘ : Continuous Θ)
    (hM : ∀ z, ‖Θ z‖ ≤ M) (hbox : ∀ z, Θ z ≠ 0 → z ∈ Ioo a b ×ˢ K)
    (hβm : AEStronglyMeasurable β (volume.restrict (slab S)))
    (hβs : ∀ s y, β (s, y) = bs s y) (x : Plane) :
    ‖∫ z : HPlane, β z * Θ (z.1, z.2 + x)‖ₑ ≤
      ENNReal.ofReal M * ∫⁻ s in Ioo a b, ∫⁻ w in K, ‖bs s (w + -x)‖ₑ := by
  set B' : HPlane → ℝ := (slab S).indicator β with hB'
  have hB'm : AEStronglyMeasurable B' volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_slab S)).2 hβm
  have hB's : ∀ s ∈ Ioo a b, ∀ y, B' (s, y) = bs s y := fun s hs y => by
    rw [hB', indicator_of_mem (mem_slab_mk (hsub hs) y), hβs]
  have h1 : ‖∫ z : HPlane, β z * Θ (z.1, z.2 + x)‖ₑ ≤
      ∫⁻ z : HPlane, ‖β z * Θ (z.1, z.2 + x)‖ₑ := eNorm_integral_le_lintegral_eNorm _
  have h2 : ∀ z : HPlane, ‖β z * Θ (z.1, z.2 + x)‖ₑ = ‖B' z * Θ (z.1, z.2 + x)‖ₑ := by
    intro z
    by_cases h : Θ (z.1, z.2 + x) = 0
    · simp [h]
    · rw [show B' z = β z from indicator_of_mem (mem_slab_mk (hsub (hbox _ h).1) z.2) β]
  have h3 : AEStronglyMeasurable (fun z : HPlane => B' z * Θ (z.1, z.2 + x))
      (volume.prod volume) :=
    (Measure.volume_eq_prod ℝ Plane ▸ hB'm).mul (hΘ.comp (by fun_prop :
      Continuous fun z : HPlane => ((z.1, z.2 + x) : HPlane))).aestronglyMeasurable
  refine h1.trans ?_
  simp only [h2]
  rw [Measure.volume_eq_prod, lintegral_prod _ h3.eNorm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun s => ?_
  by_cases hs : s ∈ Ioo a b
  · rw [indicator_of_mem hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator hK.measurableSet,
      ← lintegral_add_right_eq_self (fun y => ‖B' (s, y) * Θ (s, y + x)‖ₑ) (-x)]
    refine lintegral_mono fun w => ?_
    simp only [neg_add_cancel_right]
    by_cases hw : w ∈ K
    · rw [indicator_of_mem hw, hB's s hs, eNorm_mul, mul_comm]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM _)
    · have : Θ (s, w) = 0 := by
        by_contra h
        exact hw (hbox _ h).2
      simp [this]
  · have : ∀ y, Θ (s, y + x) = 0 := fun y => by
      by_contra h
      exact hs (hbox _ h).1
    simp [this]

/-- `P` is bounded and tends to `0` at infinity, since `β ∈ L¹_s L^p_x` with `p < ∞`. -/
private lemma translatePairing_bounded_tendsto {β Θ : HPlane → ℝ} {bs : ℝ → Plane → ℝ}
    {S a b M : ℝ} {K : Set Plane} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hK : IsCompact K)
    (hsub : Ioo a b ⊆ Ioo 0 S) (hΘ : Continuous Θ) (hM : ∀ z, ‖Θ z‖ ≤ M)
    (hbox : ∀ z, Θ z ≠ 0 → z ∈ Ioo a b ×ˢ K)
    (hβm : AEStronglyMeasurable β (volume.restrict (slab S)))
    (hβs : ∀ s y, β (s, y) = bs s y) (hbp : ∀ s ∈ Ioo 0 S, MemLp (bs s) p volume)
    (hbi : ∫⁻ s in Ioo a b, eLpNorm (bs s) p volume < ⊤) :
    (∃ C : ℝ, ∀ x : Plane, |∫ z : HPlane, β z * Θ (z.1, z.2 + x)| ≤ C) ∧
      Tendsto (fun x : Plane => ∫ z : HPlane, β z * Θ (z.1, z.2 + x)) (cocompact Plane)
        (𝓝 0) := by
  set P : Plane → ℝ := fun x => ∫ z : HPlane, β z * Θ (z.1, z.2 + x) with hPdef
  set c : ℝ≥0∞ := volume K ^ (1 - 1 / p.toReal) with hc
  have hct : c ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hK.measure_lt_top.ne
    have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
    rw [sub_nonneg, div_le_one (one_pos.trans_le hr1)]; exact hr1
  set I : Plane → ℝ → ℝ≥0∞ := fun x s => ∫⁻ w in K, ‖bs s (w + -x)‖ₑ with hI
  have hB'm : AEStronglyMeasurable ((slab S).indicator β) volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_slab S)).2 hβm
  have hImeas : ∀ x, AEMeasurable (I x) (volume.restrict (Ioo a b)) := by
    intro x
    have hmp : MeasurePreserving (fun z : HPlane => ((z.1, z.2 + -x) : HPlane))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (-x))
    have h1 : AEStronglyMeasurable (fun z : HPlane => (slab S).indicator β (z.1, z.2 + -x))
        (volume.prod volume) :=
      (Measure.volume_eq_prod ℝ Plane ▸ hB'm).comp_measurePreserving hmp
    have h2 : AEMeasurable (fun s => ∫⁻ w in K, ‖(slab S).indicator β (s, w + -x)‖ₑ)
        volume :=
      (h1.eNorm.mono_measure (Measure.prod_mono le_rfl
        Measure.restrict_le_self)).lintegral_prod_right'
    refine h2.restrict.congr ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun s hs => ?_))
    simp only [hI, indicator_of_mem (mem_slab_mk (hsub hs) _), hβs]
  have hIle : ∀ x, ∀ s ∈ Ioo a b, I x s ≤ eLpNorm (bs s) p volume * c := fun x s hs =>
    lintegral_translate_le hp1 (hbp s (hsub hs)).aestronglyMeasurable K (-x)
  have hPle : ∀ x, ‖P x‖ₑ ≤ ENNReal.ofReal M * ∫⁻ s in Ioo a b, I x s :=
    eNorm_translatePairing_le hK hsub hΘ hM hbox hβm hβs
  have hN : ∫⁻ s in Ioo a b, eLpNorm (bs s) p volume * c ≠ ⊤ := by
    rw [lintegral_mul_const' _ _ hct]
    exact ENNReal.mul_ne_top hbi.ne hct
  refine ⟨⟨(ENNReal.ofReal M * ∫⁻ s in Ioo a b, eLpNorm (bs s) p volume * c).toReal,
    fun x => ?_⟩, ?_⟩
  · have h1 : ‖P x‖ₑ ≤ ENNReal.ofReal M * ∫⁻ s in Ioo a b, eLpNorm (bs s) p volume * c := by
      refine (hPle x).trans ?_
      gcongr 1
      exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall (hIle x)))
    change |P x| ≤ _
    rw [← Real.norm_eq_abs, ← toReal_eNorm]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN) h1
  have : (cocompact Plane).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have h1 : Tendsto (fun x => ∫⁻ s in Ioo a b, I x s) (cocompact Plane)
      (𝓝 (∫⁻ _ in Ioo a b, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun s => eLpNorm (bs s) p volume * c) (Eventually.of_forall hImeas)
      (Eventually.of_forall fun x => (ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall (hIle x))) hN ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun s hs => ?_))
    exact (tendsto_lintegral_translate hp1 hp (hbp s (hsub hs)) hK).comp
      (Homeomorph.neg Plane).isClosedEmbedding.tendsto_cocompact
  rw [lintegral_zero] at h1
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) h1
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  rw [tendsto_zero_iff_eNorm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) hPle

/-- Fubini for `∫∫ β(z) W(z + x) f(x) dz dx`, with `W` and `f` continuous and compactly
supported. -/
private lemma integrable_translate_prod {β W : HPlane → ℝ} {f : Plane → ℝ} {a b : ℝ}
    {K F : Set Plane} {T : Set HPlane} (hK : IsCompact K) (hF : IsCompact F) (hT : IsCompact T)
    (hbox : T ⊆ Ioo a b ×ˢ K)
    (hβ : ∀ K' : Set Plane, IsCompact K' → IntegrableOn β (Ioo a b ×ˢ K') volume)
    (hW : Continuous W) (hf : Continuous f) (hW0 : ∀ z, z ∉ T → W z = 0)
    (hf0 : ∀ x, x ∉ F → f x = 0) :
    Integrable (Function.uncurry fun (x : Plane) (z : HPlane) =>
      β z * W (z.1, z.2 + x) * f x) (volume.prod volume) := by
  set K' : Set Plane := K - F with hK'def
  have hK' : IsCompact K' := by
    rw [hK'def, sub_eq_add_neg]
    exact hK.add hF.neg
  set R : Set HPlane := Ioo a b ×ˢ K'
  have hR : MeasurableSet R := measurableSet_Ioo.prod hK'.measurableSet
  have hRint : Integrable (R.indicator β) volume := (integrable_indicator_iff hR).2 (hβ K' hK')
  have hfc : HasCompactSupport f := HasCompactSupport.intro hF fun x hx => hf0 x hx
  have hWc : HasCompactSupport W := HasCompactSupport.intro hT fun z hz => hW0 z hz
  obtain ⟨MW, hMW⟩ := hW.bounded_above_of_compact_support hWc
  have h1 : Integrable (fun q : Plane × HPlane => f q.1 * (R.indicator β) q.2)
      (volume.prod volume) :=
    (hf.integrable_of_hasCompactSupport hfc).mul_prod hRint
  have h2 := h1.mul_bdd (c := MW) (g := fun q : Plane × HPlane => W (q.2.1, q.2.2 + q.1))
    (hW.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun q => hMW _)
  refine h2.congr (Eventually.of_forall fun q => ?_)
  obtain ⟨x, z⟩ := q
  simp only [Function.uncurry_apply_pair]
  by_cases hx : x ∈ F
  · by_cases hz : z ∈ R
    · rw [indicator_of_mem hz]; ring
    · have : W (z.1, z.2 + x) = 0 := by
        refine hW0 _ fun h => hz ?_
        have h' := hbox h
        refine ⟨h'.1, ?_⟩
        have := Set.sub_mem_sub h'.2 hx
        rwa [add_sub_cancel_right] at this
      simp [this]
  · simp [hf0 x hx]

/-- Green's identity in `x`: the Laplacian moves from the test function `φ` to `Θ(z + ·)`. -/
private lemma integral_translate_mul_lap {Θ : HPlane → ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (z : HPlane) :
    ∫ x, Θ (z.1, z.2 + x) * lap e φ x = ∫ x, lap ex Θ (z.1, z.2 + x) * φ x := by
  set g : Plane → ℝ := fun x => Θ (z.1, z.2 + x) with hg
  have hgs : ContDiff ℝ ∞ g :=
    hΘ.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))
  have hder : ∀ (W : HPlane → ℝ), ContDiff ℝ ∞ W → ∀ (k : Fin 2) (x : Plane),
      fderiv ℝ (fun x => W (z.1, z.2 + x)) x (e k) = fderiv ℝ W (z.1, z.2 + x) (ex k) := by
    intro W hW k x
    have h1 := (fderiv_comp_add_left (𝕜 := ℝ) (f := fun y => W (z.1, y)) (x := x) z.2)
    rw [show (fun x => W (z.1, z.2 + x)) = fun x => (fun y => W (z.1, y)) (z.2 + x) from rfl, h1]
    exact slice_fderiv ((hW.differentiable (by simp)).differentiableAt) k
  have hlapg : ∀ x, lap e g x = lap ex Θ (z.1, z.2 + x) := by
    intro x
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (fun x => fderiv ℝ g x (e k))
        = fun x => (fun w => fderiv ℝ Θ w (ex k)) (z.1, z.2 + x) :=
      funext fun x => hder Θ hΘ k x
    rw [this]
    exact hder _ (contDiff_dir hΘ (ex k)) k x
  have h1 : ∀ k : Fin 2, ∫ x, fderiv ℝ (fun y => fderiv ℝ φ y (e k)) x (e k) * g x
      = ∫ x, fderiv ℝ (fun y => fderiv ℝ g y (e k)) x (e k) * φ x := by
    intro k
    rw [integral_fderiv_mul_eq (contDiff_dirD hφ (e k)) (hφc.fderiv_apply ℝ (e k)) hgs]
    have := integral_fderiv_mul_eq hφ hφc (contDiff_dirD hgs (e k)) (e k)
    rw [this, neg_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have i1 : ∀ k : Fin 2,
      Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ φ y (e k)) x (e k) * g x) := fun k =>
    integrable_dirD_mul (contDiff_dirD hφ (e k)) (hφc.fderiv_apply ℝ (e k))
      hgs.continuous.locallyIntegrable _
  have i2 : ∀ k : Fin 2,
      Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ g y (e k)) x (e k) * φ x) := fun k =>
    ((contDiff_dirD (contDiff_dirD hgs (e k)) (e k)).continuous.mul
      hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have e1 : (fun x => g x * lap e φ x) = fun x =>
      fderiv ℝ (fun y => fderiv ℝ φ y (e 0)) x (e 0) * g x
      + fderiv ℝ (fun y => fderiv ℝ φ y (e 1)) x (e 1) * g x := by
    funext x; simp only [lap, Fin.sum_univ_two]; ring
  have e2 : (fun x => lap e g x * φ x) = fun x =>
      fderiv ℝ (fun y => fderiv ℝ g y (e 0)) x (e 0) * φ x
      + fderiv ℝ (fun y => fderiv ℝ g y (e 1)) x (e 1) * φ x := by
    funext x; simp only [lap, Fin.sum_univ_two]; ring
  have hsw : ∫ x, g x * lap e φ x = ∫ x, lap e g x * φ x := by
    rw [e1, e2, integral_add (i1 0) (i1 1), integral_add (i2 0) (i2 1), h1, h1]
  simpa only [hlapg] using hsw

/-- `P` is weakly harmonic, if `β` is orthogonal to `Δ_x Θ(· + (0, x))` for every `x`. -/
private lemma translatePairing_weakly_harmonic {β Θ : HPlane → ℝ} {a b : ℝ} {K : Set Plane}
    {T : Set HPlane} (hK : IsCompact K) (hT : IsCompact T) (hbox : T ⊆ Ioo a b ×ˢ K)
    (hΘ : ContDiff ℝ ∞ Θ) (hΘT : tsupport Θ ⊆ T)
    (hβ : ∀ K' : Set Plane, IsCompact K' → IntegrableOn β (Ioo a b ×ˢ K') volume)
    (htr : ∀ x : Plane, ∫ z : HPlane, β z * lap ex Θ (z.1, z.2 + x) = 0)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, (∫ z : HPlane, β z * Θ (z.1, z.2 + x)) * lap e φ x = 0 := by
  have hlapφc : Continuous (lap e φ) := by
    unfold lap
    exact continuous_finsetSum _ fun k _ =>
      (contDiff_dirD (contDiff_dirD hφ (e k)) (e k)).continuous
  have hlapφ0 : ∀ x, x ∉ tsupport φ → lap e φ x = 0 := by
    intro x hx
    have h2 : ∀ k : Fin 2, fderiv ℝ (fun y => fderiv ℝ φ y (e k)) x = 0 := fun k =>
      fderiv_of_notMem_tsupport ℝ fun h => hx (tsupport_fderiv_apply_subset ℝ (e k) h)
    simp [lap, h2]
  have i1 := integrable_translate_prod hK hφc hT hbox hβ hΘ.continuous hlapφc
    (fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hΘT h)) hlapφ0
  have i2 := integrable_translate_prod hK hφc hT hbox hβ (continuous_lap_ex hΘ) hφ.continuous
    (fun z hz => lap_ex_eq_zero hΘT hz) fun x hx => image_eq_zero_of_notMem_tsupport hx
  have e1 : ∀ x, (∫ z : HPlane, β z * Θ (z.1, z.2 + x)) * lap e φ x
      = ∫ z : HPlane, β z * Θ (z.1, z.2 + x) * lap e φ x := fun x => by
    rw [integral_mul_const]
  calc ∫ x, (∫ z : HPlane, β z * Θ (z.1, z.2 + x)) * lap e φ x
      = ∫ x, ∫ z : HPlane, β z * Θ (z.1, z.2 + x) * lap e φ x := by simp only [e1]
    _ = ∫ z : HPlane, ∫ x, β z * Θ (z.1, z.2 + x) * lap e φ x := integral_integral_swap i1
    _ = ∫ z : HPlane, ∫ x, β z * lap ex Θ (z.1, z.2 + x) * φ x := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [mul_assoc]
        rw [integral_const_mul, integral_const_mul, integral_translate_mul_lap hΘ hφ hφc]
    _ = ∫ x, ∫ z : HPlane, β z * lap ex Θ (z.1, z.2 + x) * φ x :=
        (integral_integral_swap i2).symm
    _ = 0 := by
        simp only [integral_mul_const, htr, zero_mul, integral_zero]

/-- Each space translate of `ψ` is a test function on the slab, so `B_j` is orthogonal to
`Δ_x (-∂_s - Δ) ψ (· + (0, x))`. -/
private lemma integral_df_lap_adjHeat_translate {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) {p : ℝ≥0∞} (hp1 : 1 ≤ p) {B C : ℝ → Fin 2 → Plane → ℝ}
    (hH : ∀ s ∈ Ioo 0 S, IsHelmholtz p (fun j x => A (s, x) (ex j)) (B s) (C s))
    (hBm : ∀ j, AEStronglyMeasurable (fun z : HPlane => B z.1 j z.2) (volume.restrict (slab S)))
    (hBi : ∀ a b, 0 < a → b < S → ∀ j, ∫⁻ s in Ioo a b, eLpNorm (B s j) p volume < ⊤)
    (j : Fin 2) {ψ : HPlane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψS : tsupport ψ ⊆ slab S) (x : Plane) :
    ∫ z : HPlane, B z.1 j z.2 * lap ex (adjHeat ψ) (z.1, z.2 + x) = 0 := by
  set Θ := adjHeat ψ with hΘdef
  set cx : HPlane := (0, x) with hcx
  have hadd : ∀ z : HPlane, z + cx = (z.1, z.2 + x) := fun z => by
    rw [hcx]; exact Prod.ext (add_zero _) rfl
  have hχ : ContDiff ℝ ∞ (fun z => ψ (z + cx)) := hψ.comp (contDiff_id.add contDiff_const)
  have hχc : HasCompactSupport (fun z => ψ (z + cx)) :=
    hψc.comp_homeomorph (Homeomorph.addRight cx)
  have hχS : tsupport (fun z => ψ (z + cx)) ⊆ slab S := by
    intro z hz
    have h1 : z + cx ∈ tsupport ψ :=
      tsupport_comp_subset_preimage ψ (continuous_add_const cx) hz
    have h2 := (hψS h1).1
    rw [hadd] at h2
    exact ⟨h2, mem_univ _⟩
  have h0 := integral_df_lap_adjHeat hA hp1 hH hBm hBi j hχ hχc hχS
  have h1 : adjHeat (fun z => ψ (z + cx)) = fun z => Θ (z + cx) :=
    funext fun z => adjHeat_comp_add ψ cx z
  have h2 : ∀ z, lap ex (fun z => Θ (z + cx)) z = lap ex Θ (z.1, z.2 + x) := by
    intro z
    rw [← hadd]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (fun a => fderiv ℝ (fun z => Θ (z + cx)) a (ex k))
        = fun a => (fun w => fderiv ℝ Θ w (ex k)) (a + cx) :=
      funext fun a => congrArg (fun L : HPlane →L[ℝ] ℝ => L (ex k))
        (fderiv_comp_add_right (𝕜 := ℝ) (f := Θ) (x := a) cx)
    rw [this]
    exact congrArg (fun L : HPlane →L[ℝ] ℝ => L (ex k))
      (fderiv_comp_add_right (𝕜 := ℝ) (f := fun w => fderiv ℝ Θ w (ex k)) (x := z) cx)
  rw [h1] at h0
  simpa only [h2] using h0

/-- `(∂_s - Δ) ℙ^df A_x = 0`, in the sense of distributions on `(0, S) × ℝ²`, in any gauge
(paper: `eq:A-heat`). -/
theorem helmholtz_df_heat {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {B C : ℝ → Fin 2 → Plane → ℝ}
    (hH : ∀ s ∈ Ioo 0 S, IsHelmholtz p (fun j x => A (s, x) (ex j)) (B s) (C s))
    (hBm : ∀ j, AEStronglyMeasurable (fun z : HPlane => B z.1 j z.2) (volume.restrict (slab S)))
    (hBi : ∀ a b, 0 < a → b < S → ∀ j, ∫⁻ s in Ioo a b, eLpNorm (B s j) p volume < ⊤)
    (j : Fin 2) {ψ : HPlane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψS : tsupport ψ ⊆ slab S) :
    ∫ z, B z.1 j z.2 * (-fderiv ℝ ψ z es - lap ex ψ z) = 0 := by
  change ∫ z, B z.1 j z.2 * adjHeat ψ z = 0
  set Θ := adjHeat ψ with hΘdef
  -- Step 1: the test function `Θ = (-∂_s - Δ) ψ` lives in a box `(a, b) × K` inside the slab
  have hΘ : ContDiff ℝ ∞ Θ := contDiff_adjHeat hψ
  have hΘT : tsupport Θ ⊆ tsupport ψ := tsupport_adjHeat_subset
  have hΘc : HasCompactSupport Θ := hψc.of_isClosed_subset (isClosed_tsupport _) hΘT
  obtain ⟨M, hM⟩ := hΘ.continuous.bounded_above_of_compact_support hΘc
  obtain ⟨a, b, ha, hb, hbox⟩ := exists_box hψc hψS
  set K := Prod.snd '' tsupport ψ with hKdef
  have hK : IsCompact K := hψc.image continuous_snd
  have hsub : Ioo a b ⊆ Ioo 0 S := Ioo_subset_Ioo ha.le hb.le
  have hΘbox : ∀ z, Θ z ≠ 0 → z ∈ Ioo a b ×ˢ K := fun z h =>
    hbox (hΘT (subset_tsupport _ h))
  have hBbox : ∀ K' : Set Plane, IsCompact K' →
      IntegrableOn (fun z : HPlane => B z.1 j z.2) (Ioo a b ×ˢ K') volume := fun K' hK' =>
    lintegral_box_lt_top hp1 (hBm j) (fun s hs => (hH s hs).memLp_df j) ha hb (hBi a b ha hb j) hK'
  -- Step 2: `P(x) = ∫∫ B_j Θ(· + (0, x))` is continuous, bounded and vanishes at infinity
  set P : Plane → ℝ := fun x => ∫ z : HPlane, B z.1 j z.2 * Θ (z.1, z.2 + x) with hPdef
  have hPc : Continuous P := continuous_translatePairing hK hΘ.continuous hM hΘbox hBbox
  obtain ⟨⟨C₀, hPbound⟩, hPinf⟩ := translatePairing_bounded_tendsto (bs := fun s => B s j)
    hp1 hp hK hsub hΘ.continuous hM hΘbox (hBm j) (fun _ _ => rfl)
    (fun s hs => (hH s hs).memLp_df j) (hBi a b ha hb j)
  -- Step 3: `P` is weakly harmonic
  have hPΔ : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, P x * lap e φ x = 0 := fun φ hφ hφc =>
    translatePairing_weakly_harmonic hK hψc hbox hΘ hΘT hBbox
      (integral_df_lap_adjHeat_translate hA hp1 hH hBm hBi j hψ hψc hψS) hφ hφc
  -- Step 4: hence `P = 0` by Liouville, and in particular `P(0) = 0`
  have h0 := eq_zero_of_weakly_harmonic_of_tendsto hPc hPbound hPinf hPΔ 0
  simpa only [hPdef, add_zero] using h0

end Magnetic
