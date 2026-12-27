module

public import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.MaxPrincipleKernel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import css_gwp.Conservation.FluxIntegral

/-!
# Time derivative of the integral of a density with integrable flux and a source

Let `f, g_1, g_2` be `C¹` functions on the slab `(0, T) × ℝ²` with `∂_t f = ∂^j g_j + σ`, such that
`f(t, ·)` is integrable, `‖g_j(t)‖_{L¹_x}` is locally bounded in `t`, and `t ↦ σ(t)` is continuous
into `L¹_x`. Then `∫ f(t, x) dx` is differentiable in `t`, with derivative `∫ σ(t, x) dx`.
This is the integration argument behind Lemma 4.5 and Proposition 4.8.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

variable {T : ℝ} {f σ : HPlane → ℝ} {g : Fin 2 → HPlane → ℝ}

/-- The integral of `χ ∂_t f` is the integral of `χ σ` up to the flux through the region where the
cutoff `χ` is not constant. -/
private theorem abs_integral_cutoff_deriv_sub_le (hg : ∀ j, ContDiffOn ℝ 1 (g j) (slab T))
    (heq : ∀ z ∈ slab T, fderiv ℝ f z es = (∑ j, fderiv ℝ (g j) z (ex j)) + σ z)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {K M : ℝ} (hK : 0 ≤ K)
    (hdχ : ∀ j x, |fderiv ℝ χ x (e j)| ≤ K) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hσ : Integrable (fun x : Plane => σ (t, x)))
    (hgi : ∀ j, Integrable (fun x : Plane => g j (t, x)))
    (hgM : ∀ j, ∫ x : Plane, ‖g j (t, x)‖ ≤ M) :
    |(∫ x, χ x * fderiv ℝ f (t, x) es) - ∫ x, χ x * σ (t, x)| ≤ K * (2 * M) := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hgs : ∀ j, ContDiff ℝ 1 (fun x : Plane => g j (t, x)) := fun j =>
    contDiff_slice_one (hg j) ht
  have hdg : ∀ j, Continuous fun x : Plane => fderiv ℝ (fun y => g j (t, y)) x (e j) :=
    fun j => ((hgs j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hχ' : ∀ j, Continuous fun x : Plane => fderiv ℝ χ x (e j) := fun j =>
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint1 : ∀ j, Integrable fun x => fderiv ℝ (fun y => g j (t, y)) x (e j) * χ x :=
    fun j => ((hdg j).mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hint2 : ∀ j, Integrable fun x => g j (t, x) * fderiv ℝ χ x (e j) := fun j =>
    ((hgs j).continuous.mul (hχ' j)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (e j)).mul_left
  have hχσ : Integrable fun x => χ x * σ (t, x) := by
    obtain ⟨B, hB⟩ := hχ.continuous.bounded_above_of_compact_support hc
    exact hσ.bdd_mul hχ.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  have h2 : ∀ x : Plane, χ x * fderiv ℝ f (t, x) es =
      (∑ j, fderiv ℝ (fun y => g j (t, y)) x (e j) * χ x) + χ x * σ (t, x) := by
    intro x
    have hz : slab T ∈ 𝓝 ((t, x) : HPlane) := hopen.mem_nhds ⟨ht, mem_univ x⟩
    rw [heq _ ⟨ht, mem_univ x⟩, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_slice (((hg j).contDiffAt hz).differentiableAt one_ne_zero), mul_comm]
    rfl
  have h1 : (∫ x, χ x * fderiv ℝ f (t, x) es) - (∫ x, χ x * σ (t, x)) =
      -∑ j, ∫ x, g j (t, x) * fderiv ℝ χ x (e j) := by
    simp only [h2]
    rw [integral_add (integrable_finsetSum _ fun j _ => hint1 j) hχσ,
      integral_finsetSum _ fun j _ => hint1 j, add_sub_cancel_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (hint1 j) (hint2 j)
      (((hgs j).continuous.mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun y _ => (hgs j).differentiable one_ne_zero y)
      fun y _ => hχ.differentiable (by simp) y, neg_neg]
  have h3 : ∀ j, |∫ x, g j (t, x) * fderiv ℝ χ x (e j)| ≤ K * M := by
    intro j
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hgi j).norm.const_mul K)
      (Eventually.of_forall fun x => ?_)).trans ?_
    · rw [norm_mul, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hdχ j x) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hgM j) hK
  rw [h1, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h3 j).trans_eq ?_)
  simp
  ring

/-- The fundamental theorem of calculus and Fubini for the cut off integral. -/
private theorem integral_cutoff_increment (hf : ContDiffOn ℝ 1 f (slab T)) {χ : Plane → ℝ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) {s t : ℝ} (hsub : uIcc s t ⊆ Ioo 0 T) :
    IntervalIntegrable (fun τ => ∫ x, χ x * fderiv ℝ f (τ, x) es) volume s t ∧
      (∫ x, χ x * f (t, x)) - (∫ x, χ x * f (s, x)) =
        ∫ τ in s..t, ∫ x, χ x * fderiv ℝ f (τ, x) es := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hd : ContinuousOn (fun z => fderiv ℝ f z es) (slab T) :=
    (hf.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const
  set F : ℝ → Plane → ℝ := fun τ x => χ x * fderiv ℝ f (τ, x) es with hF
  have hFc : ContinuousOn (fun z : ℝ × Plane => F z.1 z.2) (uIcc s t ×ˢ univ) :=
    (hχ.comp continuous_snd).continuousOn.mul (hd.mono (prod_mono hsub Subset.rfl))
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc s t)).prod volume) := by
    have h1 : IntegrableOn (fun z : ℝ × Plane => F z.1 z.2) (uIcc s t ×ˢ tsupport χ) :=
      (hFc.mono (prod_mono Subset.rfl (subset_univ _))).integrableOn_compact
        (isCompact_uIcc.prod hc)
    have h2 : IntegrableOn (fun z : ℝ × Plane => F z.1 z.2) (uIcc s t ×ˢ univ) := by
      refine h1.of_forall_sdiff_eq_zero (measurableSet_uIcc.prod MeasurableSet.univ) ?_
      rintro ⟨τ, x⟩ ⟨hz, hz'⟩
      have hx : x ∉ tsupport χ := fun hx => hz' ⟨hz.1, hx⟩
      simp [hF, image_eq_zero_of_notMem_tsupport hx]
    have h3 := h2.mono_set (prod_mono uIoc_subset_uIcc (Subset.rfl (s := (univ : Set Plane))))
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at h3
  have hint : ∀ τ ∈ uIcc s t, Integrable (fun x => χ x * f (τ, x)) := fun τ hτ =>
    (hχ.mul (contDiff_slice_one hf (hsub hτ)).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  have hftc : ∀ x, χ x * f (t, x) - χ x * f (s, x) = ∫ τ in s..t, F τ x := by
    intro x
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => χ x * f (τ, x))
      (fun τ hτ => ?_) ?_
    · have hz : slab T ∈ 𝓝 ((τ, x) : HPlane) := hopen.mem_nhds ⟨hsub hτ, mem_univ x⟩
      have h1 : HasFDerivAt f (fderiv ℝ f (τ, x)) (τ, x) :=
        ((hf.contDiffAt hz).differentiableAt one_ne_zero).hasFDerivAt
      have h2 : HasDerivAt (fun τ : ℝ => ((τ, x) : HPlane)) es τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
      exact (h1.comp_hasDerivAt τ h2).const_mul _
    · exact (hFc.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ => ⟨hτ, mem_univ x⟩).intervalIntegrable
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff]
    exact hFi.integral_prod_left
  · rw [← integral_sub (hint t right_mem_uIcc) (hint s left_mem_uIcc),
      intervalIntegral_integral_swap hFi]
    exact integral_congr_ae (Eventually.of_forall hftc)

/-- If `∂_t f = ∂^j g_j + σ` on `(0, T) × ℝ²`, the slices of `f` are integrable, the flux `g` is
locally bounded in `L¹_x` and the source `σ` is continuous in time with values in `L¹_x`, then
`d/dt ∫ f(t, x) dx = ∫ σ(t, x) dx`. -/
theorem hasDerivAt_integral_slice_of_flux (hf : ContDiffOn ℝ 1 f (slab T))
    (hg : ∀ j, ContDiffOn ℝ 1 (g j) (slab T))
    (heq : ∀ z ∈ slab T, fderiv ℝ f z es = (∑ j, fderiv ℝ (g j) z (ex j)) + σ z)
    (hfi : ∀ t ∈ Ioo 0 T, Integrable (fun x : Plane => f (t, x)))
    (hgL : ∀ t ∈ Ioo 0 T, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ s in 𝓝 t, ∀ j,
      eLpNorm (fun x : Plane => g j (s, x)) 1 volume ≤ M)
    (hσi : ∀ t ∈ Ioo 0 T, Integrable (fun x : Plane => σ (t, x)))
    (hσc : ∀ t ∈ Ioo 0 T,
      Tendsto (fun s => eLpNorm (fun x : Plane => σ (s, x) - σ (t, x)) 1 volume) (𝓝 t) (𝓝 0)) :
    ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => ∫ x : Plane, f (s, x)) (∫ x : Plane, σ (t, x)) t := by
  intro t ht
  set S : ℝ → ℝ := fun τ => ∫ x : Plane, σ (τ, x) with hS
  have hL1 : ∀ u : Plane → ℝ, Integrable u → ∫ x, ‖u x‖ = (eLpNorm u 1 volume).toReal :=
    fun u hu => by
      rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable,
        integral_norm_eq_lintegral_eNorm hu.aestronglyMeasurable]
  -- continuity of the source integral
  have hdist : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T,
      ‖S a - S b‖ ≤ (eLpNorm (fun x : Plane => σ (a, x) - σ (b, x)) 1 volume).toReal := by
    intro a ha b hb
    have hi : Integrable fun x : Plane => σ (a, x) - σ (b, x) := (hσi a ha).sub (hσi b hb)
    rw [hS]
    simp only
    rw [← integral_sub (hσi a ha) (hσi b hb), ← hL1 _ hi]
    exact norm_integral_le_integral_norm _
  have hScont : ∀ a ∈ Ioo 0 T, ContinuousAt S a := by
    intro a ha
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hσc a ha)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [isOpen_Ioo.mem_nhds ha] with s hs
    exact hdist s hs a ha
  -- a neighbourhood of `t` with uniform bounds
  obtain ⟨M, hM, hgM⟩ := hgL t ht
  have hSb : ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 T ∧
      eLpNorm (fun x : Plane => σ (s, x) - σ (t, x)) 1 volume ≤ 1 :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds ht)
      ((hσc t ht).eventually (Iic_mem_nhds zero_lt_one))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hgM.and hSb)
  set B : ℝ := (∫ x : Plane, ‖σ (t, x)‖) + 1 with hB
  have hσB : ∀ s ∈ Metric.ball t δ, ∫ x : Plane, ‖σ (s, x)‖ ≤ B := by
    intro s hs
    obtain ⟨-, hsT, h1⟩ := hball s hs
    have hi : Integrable fun x : Plane => σ (s, x) - σ (t, x) := (hσi s hsT).sub (hσi t ht)
    have h2 : ∫ x : Plane, ‖σ (s, x) - σ (t, x)‖ ≤ 1 := by
      rw [hL1 _ hi]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    have h3 : ∫ x : Plane, ‖σ (s, x)‖ ≤
        (∫ x : Plane, ‖σ (t, x)‖) + ∫ x : Plane, ‖σ (s, x) - σ (t, x)‖ := by
      rw [← integral_add (hσi t ht).norm hi.norm]
      exact integral_mono (hσi s hsT).norm ((hσi t ht).norm.add hi.norm)
        fun x => norm_le_norm_add_norm_sub' _ _
    linarith only [h2, h3, hB]
  obtain ⟨χ, C, hC, hχ⟩ := exists_spaceCutoff
  -- the increment formula
  have hinc : ∀ s ∈ Metric.ball t δ,
      (∫ x : Plane, f (s, x)) - (∫ x : Plane, f (t, x)) = ∫ τ in t..s, S τ := by
    intro s hs
    have htb : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
    have hsubb : uIcc t s ⊆ Metric.ball t δ := by
      rw [Real.ball_eq_Ioo] at htb hs ⊢
      exact ordConnected_Ioo.uIcc_subset htb hs
    have hsub : uIcc t s ⊆ Ioo 0 T := fun τ hτ => (hball τ (hsubb hτ)).2.1
    set P : ℕ → ℝ → ℝ := fun n τ => ∫ x, χ n x * σ (τ, x) with hP
    have hPb : ∀ n, ∀ τ ∈ uIcc t s, ‖P n τ‖ ≤ B := by
      intro n τ hτ
      refine (norm_integral_le_of_norm_le (hσi τ (hsub hτ)).norm
        (Eventually.of_forall fun x => ?_)).trans (hσB τ (hsubb hτ))
      rw [norm_mul, Real.norm_of_nonneg ((hχ n).2.2.1 x)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hχ n).2.2.2.1 x)
    have hPc : ∀ n, ContinuousOn (P n) (uIcc t s) := by
      intro n τ hτ
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hσc τ (hsub hτ))
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
      filter_upwards [isOpen_Ioo.mem_nhds (hsub hτ)] with a ha
      have hi : Integrable fun x : Plane => σ (a, x) - σ (τ, x) :=
        (hσi a ha).sub (hσi τ (hsub hτ))
      have hm : ∀ b ∈ Ioo 0 T, Integrable fun x => χ n x * σ (b, x) := fun b hb =>
        (hσi b hb).bdd_mul (c := 1) (hχ n).1.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg ((hχ n).2.2.1 x)]
            exact (hχ n).2.2.2.1 x)
      simp only [hP, Function.comp_apply]
      rw [← integral_sub (hm a ha) (hm τ (hsub hτ)), ← hL1 _ hi]
      refine norm_integral_le_of_norm_le hi.norm (Eventually.of_forall fun x => ?_)
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg ((hχ n).2.2.1 x)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hχ n).2.2.2.1 x)
    have hkey : ∀ n : ℕ,
        |((∫ x, χ n x * f (s, x)) - ∫ x, χ n x * f (t, x)) - ∫ τ in t..s, P n τ| ≤
          C / ((n : ℝ) + 1) * (2 * M.toReal) * |s - t| := by
      intro n
      obtain ⟨hhi, hheq⟩ := integral_cutoff_increment hf (hχ n).1.continuous (hχ n).2.1 hsub
      rw [hheq, ← intervalIntegral.integral_sub hhi (hPc n).intervalIntegrable,
        ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
      have hτ' := uIoc_subset_uIcc hτ
      have hgi : ∀ j, MemLp (fun x : Plane => g j (τ, x)) 1 volume := fun j =>
        (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
          (lt_of_le_of_lt ((hball τ (hsubb hτ')).1 j) hM.lt_top)
      rw [Real.norm_eq_abs]
      refine abs_integral_cutoff_deriv_sub_le hg heq (hχ n).1 (hχ n).2.1 (by positivity)
        (hχ n).2.2.2.2.2.1 (hsub hτ') (hσi τ (hsub hτ'))
        (fun j => memLp_one_iff_integrable.1 (hgi j)) fun j => ?_
      rw [hL1 _ (memLp_one_iff_integrable.1 (hgi j))]
      exact ENNReal.toReal_mono hM ((hball τ (hsubb hτ')).1 j)
    have hlimf : ∀ a ∈ uIcc t s,
        Tendsto (fun n => ∫ x, χ n x * f (a, x)) atTop (𝓝 (∫ x, f (a, x))) := fun a ha =>
      tendsto_integral_cutoff (fun n => (hχ n).1) (fun n => (hχ n).2.2.1)
        (fun n => (hχ n).2.2.2.1) (fun n => (hχ n).2.2.2.2.1) (hfi a (hsub ha))
    have hlimP : Tendsto (fun n => ∫ τ in t..s, P n τ) atTop (𝓝 (∫ τ in t..s, S τ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
        (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
        intervalIntegrable_const (Eventually.of_forall fun τ hτ => ?_)
      · exact ((hPc n).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · exact Eventually.of_forall fun τ hτ => hPb n τ (uIoc_subset_uIcc hτ)
      · exact tendsto_integral_cutoff (fun n => (hχ n).1) (fun n => (hχ n).2.2.1)
          (fun n => (hχ n).2.2.2.1) (fun n => (hχ n).2.2.2.2.1)
          (hσi τ (hsub (uIoc_subset_uIcc hτ)))
    have h0 : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1) * (2 * M.toReal) * |s - t|) atTop
        (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (C * (2 * M.toReal) * |s - t|)
      rw [mul_zero] at h
      exact h.congr fun n => by ring
    have h := tendsto_nhds_unique
      (((hlimf s right_mem_uIcc).sub (hlimf t left_mem_uIcc)).sub hlimP)
      (squeeze_zero_norm hkey h0)
    linarith only [h]
  have hsm : StronglyMeasurableAtFilter S (𝓝 t) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hScont t ht
  have hder : HasDerivAt (fun s => ∫ τ in t..s, S τ) (S t) t :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hsm (hScont t ht)
  refine (hder.add_const (∫ x : Plane, f (t, x))).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  rw [← hinc s hs, sub_add_cancel]

end Magnetic
