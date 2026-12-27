module

public import css_gwp.Caloric.Envelope
public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.Evolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The `L²_{ds/s}` bound for the envelope of a finite family of slice norms

For smooth `u_i` on `(0, T) × ℝ²` and `0 < S < T`, the envelope of
`(∑_i ‖u_i(s)‖²_{L²})^{1/2}` is bounded in `L²_{ds/s}(0, S)` by the `L²_{ds/s}(0, S)` norms of
`‖u_i(s)‖_{L²}` and `‖s ∂_s u_i(s)‖_{L²}`. No decay of `u_i` at spatial infinity is needed: one
applies `maxEnv_L2_bound` to spatially truncated integrals and passes to the limit.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `maxEnv S g` is measurable in `s` (without any assumption on `g`). -/
theorem aemeasurable_maxEnv (S : ℝ) (g : ℝ → ℝ≥0∞) :
    AEMeasurable (maxEnv S g) (volume.restrict (Ioo 0 S)) := by
  set G : ℝ → ℝ≥0∞ := fun t => ⨆ r : Ioc (0 : ℝ) S,
    ENNReal.ofReal (Real.exp (-((1 / 1000 : ℝ) * |Real.log r - t|))) * g r with hG
  have hGm : Measurable G := by
    refine LowerSemicontinuous.measurable (lowerSemicontinuous_iSup fun r => ?_)
    refine Continuous.lowerSemicontinuous ?_
    refine continuous_iff_continuousAt.2 fun t => ?_
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl ?_)
    · exact (ENNReal.continuous_ofReal.comp (by fun_prop)).continuousAt
    · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine (hGm.comp Real.measurable_log).aemeasurable.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
  have hker : ∀ r ∈ Ioc (0 : ℝ) S,
      min ((r / s) ^ (1 / 1000 : ℝ)) ((s / r) ^ (1 / 1000 : ℝ)) =
        Real.exp (-((1 / 1000 : ℝ) * |Real.log r - Real.log s|)) := by
    intro r hr
    have hs0 := hs.1
    have hr0 := hr.1
    rw [Real.rpow_def_of_pos (div_pos hr0 hs0), Real.rpow_def_of_pos (div_pos hs0 hr0),
      Real.log_div hr0.ne' hs0.ne', Real.log_div hs0.ne' hr0.ne', ← Real.exp_monotone.map_min]
    congr 1
    rcases le_total (Real.log s) (Real.log r) with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h), min_eq_right (by linarith only [h])]
      ring
    · rw [abs_of_nonpos (sub_nonpos.2 h), min_eq_left (by linarith only [h])]
      ring
  simp only [Function.comp, hG, maxEnv]
  rw [iSup_subtype']
  exact iSup_congr fun r => by rw [hker r r.2]

/-- The envelope of a lower limit is at most the lower limit of the envelopes. -/
private lemma maxEnv_le_liminf {S s : ℝ} {g : ℝ → ℝ≥0∞} {gn : ℕ → ℝ → ℝ≥0∞}
    (h : ∀ r ∈ Ioc 0 S, g r ≤ liminf (fun n => gn n r) atTop) :
    maxEnv S g s ≤ liminf (fun n => maxEnv S (gn n) s) atTop := by
  refine iSup₂_le fun r hr => ?_
  refine (mul_le_mul' le_rfl (h r hr)).trans ?_
  rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  exact le_iSup₂ (f := fun r (_ : r ∈ Ioc 0 S) =>
    ENNReal.ofReal (min ((r / s) ^ (1 / 1000 : ℝ)) ((s / r) ^ (1 / 1000 : ℝ))) * gn n r) r hr

/-- The truncation `max 0 (min 1 (n + 1 - |x|))`. -/
private noncomputable def trunc (n : ℕ) (x : Plane) : ℝ := max 0 (min 1 (n + 1 - ‖x‖))

private lemma continuous_trunc (n : ℕ) : Continuous (trunc n) := by unfold trunc; fun_prop

private lemma trunc_nonneg (n : ℕ) (x : Plane) : 0 ≤ trunc n x := le_max_left _ _

private lemma trunc_le_one (n : ℕ) (x : Plane) : trunc n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trunc_eq_zero {n : ℕ} {x : Plane} (h : (n : ℝ) + 1 ≤ ‖x‖) : trunc n x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith only [h]))

private lemma trunc_eventually_one (x : Plane) : ∀ᶠ n : ℕ in atTop, trunc n x = 1 := by
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
  have h : ‖x‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  unfold trunc
  rw [min_eq_left (by linarith only [h]), max_eq_right zero_le_one]

private lemma integrable_trunc_mul (n : ℕ) {g : Plane → ℝ} (hg : Continuous g) :
    Integrable (fun x => trunc n x ^ 2 * g x) := by
  refine (((continuous_trunc n).pow 2).mul hg).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (n + 1)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simp [trunc_eq_zero hx.le]

/-- Differentiation of a truncated square integral in heat-time. -/
private lemma hasDerivAt_trunc_integral {T s : ℝ} {u : HPlane → ℂ}
    (hu : ContDiffOn ℝ ∞ u (slab T)) (hs : s ∈ Ioo 0 T) (n : ℕ) :
    HasDerivAt (fun r => ∫ x, trunc n x ^ 2 * ‖u (r, x)‖ ^ 2)
      (∫ x, trunc n x ^ 2 * (2 * inner ℝ (u (s, x)) (fderiv ℝ u (s, x) es))) s := by
  set δ : ℝ := min s (T - s) / 2 with hδ
  have hδ0 : 0 < δ := by
    have := lt_min hs.1 (sub_pos.2 hs.2)
    positivity
  have hball : Metric.closedBall s δ ⊆ Ioo 0 T := by
    intro r hr
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hr
    have h1 := min_le_left s (T - s)
    have h2 := min_le_right s (T - s)
    have h3 := lt_min hs.1 (sub_pos.2 hs.2)
    exact ⟨by linarith only [hr.1, h1, h3, hδ], by linarith only [hr.2, h2, h3, hδ]⟩
  have hud : ContinuousOn (fun z => fderiv ℝ u z es) (slab T) :=
    (hu.continuousOn_fderiv_of_isOpen (isOpen_slab T) (by simp)).clm_apply continuousOn_const
  set F' : ℝ → Plane → ℝ := fun r x =>
    trunc n x ^ 2 * (2 * inner ℝ (u (r, x)) (fderiv ℝ u (r, x) es)) with hF'
  have hcont : ContinuousOn (fun z : HPlane => 2 * inner ℝ (u z) (fderiv ℝ u z es)) (slab T) :=
    continuousOn_const.mul (hu.continuousOn.inner hud)
  have hK : IsCompact (Metric.closedBall s δ ×ˢ Metric.closedBall (0 : Plane) (n + 1)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hcont.mono fun z hz => mem_slab.2 (hball hz.1))
  have hslice : ∀ r ∈ Ioo 0 T, Continuous fun x : Plane => ‖u (r, x)‖ ^ 2 := fun r hr =>
    ((continuous_slice_of_continuousOn_slab hu.continuousOn hr).norm).pow 2
  have hF's : Continuous (F' s) :=
    ((continuous_trunc n).pow 2).mul (continuous_slice_of_continuousOn_slab hcont hs)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => trunc n x ^ 2 * ‖u (r, x)‖ ^ 2) (F' := F')
    (bound := (Metric.closedBall (0 : Plane) (n + 1)).indicator fun _ => M)
    (Metric.closedBall_mem_nhds s hδ0) ?_ (integrable_trunc_mul n (hslice s hs))
    hF's.aestronglyMeasurable ?_ ?_ ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact (integrable_trunc_mul n (hslice r hr)).aestronglyMeasurable
  · refine Eventually.of_forall fun x r hr => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Plane) (n + 1)
    · rw [indicator_of_mem hx]
      have h1 := hM (r, x) ⟨hr, hx⟩
      have h2 : trunc n x ^ 2 ≤ 1 := pow_le_one₀ (trunc_nonneg n x) (trunc_le_one n x)
      rw [hF', norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans h1
    · rw [indicator_of_notMem hx]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      simp [hF', trunc_eq_zero hx.le]
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  · refine Eventually.of_forall fun x r hr => ?_
    exact ((hasDerivAt_slice_of_contDiffOn hu (hball hr) x).norm_sq).const_mul _

private lemma eNorm_sq_ofReal_norm (w : ℂ) : ENNReal.ofReal (‖w‖ ^ 2) = ‖w‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma ennreal_liminf_rpow (a : ℕ → ℝ≥0∞) {y : ℝ} (hy : 0 < y) :
    (liminf a atTop) ^ y = liminf (fun n => a n ^ y) atTop :=
  OrderIso.liminf_apply (ENNReal.orderIsoRpow y hy)

/-- **The envelope of a finite family of slice norms.** The envelope of
`(∑_i ‖u_i(s)‖²)^{1/2}` is bounded in `L²_{ds/s}(0, S)` by `‖u_i‖` and `‖s ∂_s u_i‖`. -/
theorem lintegral_maxEnv_sqrtSum_le : ∃ K : ℝ≥0, ∀ {ι : Type} [Fintype ι] (S T : ℝ),
    0 < S → S < T → ∀ u : ι → HPlane → ℂ, (∀ i, ContDiffOn ℝ ∞ (u i) (slab T)) →
    ∫⁻ s in Ioo 0 S, maxEnv S (fun r =>
        (∑ i, eLpNorm (fun x : Plane => u i (r, x)) 2 volume ^ 2) ^ (1 / 2 : ℝ)) s ^ 2 *
          ENNReal.ofReal s⁻¹ ≤
      K * ∑ i, ∫⁻ s in Ioo 0 S,
        (eLpNorm (fun x : Plane => u i (s, x)) 2 volume ^ 2 +
          eLpNorm (fun x : Plane => s • fderiv ℝ (u i) (s, x) es) 2 volume ^ 2) *
            ENNReal.ofReal s⁻¹ := by
  obtain ⟨C, hC⟩ := maxEnv_L2_bound
  refine ⟨2 * C, fun {ι} _ S T hS hT u hu => ?_⟩
  set N : ι → ℝ → ℝ≥0∞ := fun i s => eLpNorm (fun x : Plane => u i (s, x)) 2 volume with hN
  set M : ι → ℝ → ℝ≥0∞ := fun i s =>
    eLpNorm (fun x : Plane => s • fderiv ℝ (u i) (s, x) es) 2 volume with hM
  have hud : ∀ i, ContinuousOn (fun z => z.1 • fderiv ℝ (u i) z es) (slab T) := fun i =>
    continuous_fst.continuousOn.smul
      (((hu i).continuousOn_fderiv_of_isOpen (isOpen_slab T) (by simp)).clm_apply
        continuousOn_const)
  have hsl : ∀ i, ∀ r ∈ Ioo 0 T, Continuous fun x : Plane => u i (r, x) := fun i r hr =>
    continuous_slice_of_continuousOn_slab (hu i).continuousOn hr
  have hsld : ∀ i, ∀ r ∈ Ioo 0 T,
      Continuous fun x : Plane => r • fderiv ℝ (u i) (r, x) es := fun i r hr =>
    continuous_slice_of_continuousOn_slab (hud i) hr
  have hNsq : ∀ i, ∀ r ∈ Ioo 0 T, N i r ^ 2 = ∫⁻ x, ‖u i (r, x)‖ₑ ^ 2 := fun i r hr =>
    eLpNorm_two_sq (hsl i r hr).aestronglyMeasurable
  have hMsq : ∀ i, ∀ r ∈ Ioo 0 T,
      M i r ^ 2 = ∫⁻ x, ‖r • fderiv ℝ (u i) (r, x) es‖ₑ ^ 2 := fun i r hr =>
    eLpNorm_two_sq (hsld i r hr).aestronglyMeasurable
  set f : ℕ → ℝ → ℝ := fun n r => ∑ i, ∫ x, trunc n x ^ 2 * ‖u i (r, x)‖ ^ 2 with hf
  set f' : ℕ → ℝ → ℝ := fun n r => ∑ i, ∫ x, trunc n x ^ 2 *
    (2 * inner ℝ (u i (r, x)) (fderiv ℝ (u i) (r, x) es)) with hf'
  have hf0 : ∀ n r, 0 ≤ f n r := fun n r =>
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity
  have hfd : ∀ n, ∀ r ∈ Ioo 0 T, HasDerivAt (f n) (f' n r) r := fun n r hr =>
  by
    have h := HasDerivAt.sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      hasDerivAt_trunc_integral (hu i) hr n
    simpa only [Finset.sum_fn] using h
  have hIT : Ioc 0 S ⊆ Ioo 0 T := Ioc_subset_Ioo_right hT
  have hIS : Ioo 0 S ⊆ Ioo 0 T := Ioo_subset_Ioc_self.trans hIT
  have hfN : ∀ n, ∀ r ∈ Ioo 0 T, ENNReal.ofReal (f n r) =
      ∫⁻ x, ∑ i, ENNReal.ofReal (trunc n x ^ 2 * ‖u i (r, x)‖ ^ 2) := by
    intro n r hr
    rw [lintegral_finsetSum' _ fun i _ => ?_]
    · rw [hf]
      dsimp only
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun x => by positivity]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact ofReal_integral_eq_lintegral_ofReal
        (integrable_trunc_mul n ((hsl i r hr).norm.pow 2))
        (Eventually.of_forall fun x => by positivity)
    · exact (ENNReal.continuous_ofReal.comp
        (((continuous_trunc n).pow 2).mul ((hsl i r hr).norm.pow 2))).aemeasurable
  have hle : ∀ n, ∀ r ∈ Ioo 0 T, ENNReal.ofReal (f n r) ≤ ∑ i, N i r ^ 2 := by
    intro n r hr
    rw [hfN n r hr, Finset.sum_congr rfl fun i _ => hNsq i r hr,
      ← lintegral_finsetSum' _ (f := fun i x => ‖u i (r, x)‖ₑ ^ 2)
        fun i _ => ((hsl i r hr).eNorm.measurable.pow_const 2).aemeasurable]
    refine lintegral_mono fun x => Finset.sum_le_sum fun i _ => ?_
    rw [← eNorm_sq_ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) ?_)
    exact pow_le_one₀ (trunc_nonneg n x) (trunc_le_one n x)
  have hlim : ∀ r ∈ Ioo 0 T,
      ∑ i, N i r ^ 2 ≤ liminf (fun n => ENNReal.ofReal (f n r)) atTop := by
    intro r hr
    have hm : ∀ n, AEMeasurable
        (fun x => ∑ i, ENNReal.ofReal (trunc n x ^ 2 * ‖u i (r, x)‖ ^ 2)) volume := fun n =>
      Finset.aemeasurable_fun_sum _ fun i _ => (ENNReal.continuous_ofReal.comp
        (((continuous_trunc n).pow 2).mul ((hsl i r hr).norm.pow 2))).aemeasurable
    simp only [hfN _ r hr]
    refine le_trans ?_ (lintegral_liminf_le' hm)
    rw [Finset.sum_congr rfl fun i _ => hNsq i r hr,
      ← lintegral_finsetSum' _ (f := fun i x => ‖u i (r, x)‖ₑ ^ 2)
        fun i _ => ((hsl i r hr).eNorm.measurable.pow_const 2).aemeasurable]
    refine lintegral_mono fun x => ?_
    refine le_of_eq (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
    filter_upwards [trunc_eventually_one x] with n hn
    exact Finset.sum_congr rfl fun i _ => by rw [hn, one_pow, one_mul, eNorm_sq_ofReal_norm]
  have hder : ∀ n, ∀ r ∈ Ioo 0 T, ‖r * f' n r‖ₑ ≤ ∑ i, (N i r ^ 2 + M i r ^ 2) := by
    intro n r hr
    rw [hf']
    dsimp only
    rw [Finset.mul_sum]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [hNsq i r hr, hMsq i r hr,
      ← lintegral_add_left' ((hsl i r hr).eNorm.measurable.pow_const 2).aemeasurable,
      ← integral_const_mul]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
    rw [← eNorm_sq_ofReal_norm (u i (r, x)),
      ← eNorm_sq_ofReal_norm (r • fderiv ℝ (u i) (r, x) es),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    set a := u i (r, x)
    set b := fderiv ℝ (u i) (r, x) es
    have h1 : |inner ℝ a (r • b)| ≤ ‖a‖ * ‖r • b‖ := abs_real_inner_le_norm _ _
    have h2 : trunc n x ^ 2 ≤ 1 := pow_le_one₀ (trunc_nonneg n x) (trunc_le_one n x)
    have h3 : r * (trunc n x ^ 2 * (2 * inner ℝ a b)) =
        trunc n x ^ 2 * (2 * inner ℝ a (r • b)) := by
      rw [real_inner_smul_right]
      ring
    rw [h3, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (trunc n x)), abs_mul,
      abs_two]
    refine (mul_le_of_le_one_left (by positivity) h2).trans ?_
    nlinarith only [h1, sq_nonneg (‖a‖ - ‖r • b‖)]
  -- the bound for each truncation
  set R := ∑ i, ∫⁻ s in Ioo 0 S, (N i s ^ 2 + M i s ^ 2) * ENNReal.ofReal s⁻¹ with hR
  have hwm : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹ := by fun_prop
  have hNm : ∀ i, AEMeasurable (N i) (volume.restrict (Ioo 0 S)) := fun i =>
    aemeasurable_sliceNorm ((hu i).continuousOn.mono (prod_mono
      (Ioo_subset_Ioo_right hT.le) Subset.rfl)) 2
  have hMm : ∀ i, AEMeasurable (M i) (volume.restrict (Ioo 0 S)) := fun i =>
    aemeasurable_sliceNorm ((hud i).mono (prod_mono
      (Ioo_subset_Ioo_right hT.le) Subset.rfl)) 2
  have hsum : ∫⁻ s in Ioo 0 S, (∑ i, (N i s ^ 2 + M i s ^ 2)) * ENNReal.ofReal s⁻¹ = R := by
    simp only [Finset.sum_mul]
    exact lintegral_finsetSum' _ fun i _ =>
      (((hNm i).pow_const 2).add ((hMm i).pow_const 2)).mul hwm.aemeasurable
  have hbound : ∀ n, ∫⁻ s in Ioo 0 S, maxEnv S (fun r => ENNReal.ofReal (√(f n r))) s ^ 2 *
      ENNReal.ofReal s⁻¹ ≤ (2 * C : ℝ≥0) * R := by
    intro n
    refine (hC S (f n) (f' n) hS (fun r _ => hf0 n r)
      (fun r hr => (hfd n r (hIT hr)).continuousAt.continuousWithinAt)
      (fun r hr => hfd n r (hIS hr))).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_comm (2 : ℝ≥0∞), mul_assoc, two_mul]
    refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
    · rw [← hsum]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs => mul_le_mul' ?_ le_rfl
      exact (hle n s (hIS hs)).trans (Finset.sum_le_sum fun i _ => le_self_add)
    · rw [← hsum]
      exact setLIntegral_mono' measurableSet_Ioo fun s hs =>
        mul_le_mul' (hder n s (hIS hs)) le_rfl
  have hpt : ∀ s ∈ Ioo 0 S,
      maxEnv S (fun r => (∑ i, N i r ^ 2) ^ (1 / 2 : ℝ)) s ^ 2 * ENNReal.ofReal s⁻¹ ≤
        liminf (fun n => maxEnv S (fun r => ENNReal.ofReal (√(f n r))) s ^ 2 *
          ENNReal.ofReal s⁻¹) atTop := by
    intro s _
    have h1 : maxEnv S (fun r => (∑ i, N i r ^ 2) ^ (1 / 2 : ℝ)) s ≤
        liminf (fun n => maxEnv S (fun r => ENNReal.ofReal (√(f n r))) s) atTop := by
      refine maxEnv_le_liminf (gn := fun n r => ENNReal.ofReal (√(f n r))) fun r hr => ?_
      refine (ENNReal.rpow_le_rpow (hlim r (hIT hr)) (by norm_num)).trans_eq ?_
      rw [ennreal_liminf_rpow _ (by norm_num)]
      congr 1
      funext n
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (hf0 n r) (by norm_num)]
    have h2 := ENNReal.rpow_le_rpow h1 (z := 2) (by norm_num)
    rw [ennreal_liminf_rpow _ two_pos] at h2
    simp only [ENNReal.rpow_two] at h2
    refine (mul_le_mul' h2 le_rfl).trans_eq ?_
    rw [mul_comm, ← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    simp only [mul_comm (ENNReal.ofReal s⁻¹)]
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
  refine (lintegral_liminf_le' fun n => ?_).trans ?_
  · exact ((aemeasurable_maxEnv S _).pow_const 2).mul hwm.aemeasurable
  · exact liminf_le_of_frequently_le' (Frequently.of_forall hbound)

end Magnetic
