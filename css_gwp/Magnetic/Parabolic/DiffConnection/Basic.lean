module

public import css_gwp.Magnetic.Defs
public import css_gwp.Magnetic.HelmholtzTransport.Basic
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.YangMillsHeatFlow
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Initial traces, curvature and divergence of a difference of connections

Helpers for `css_gwp.Magnetic.Parabolic.DiffConnection`: testing initial traces against test
functions, the identities `δF₁₂(0) = ∂₁δa₂ - ∂₂δa₁` and `div δA(s) = div δa` in caloric gauge.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

namespace Magnetic.DiffConnection

open Magnetic.HelmholtzTransport


/-! ### Initial traces tested against a function -/

/-- An `L^p_loc` trace of continuous slices is itself locally `L^p`. -/
lemma memLp_of_hasTrace {S : ℝ} (hS : 0 < S) {p : ℝ≥0∞} {U : HPlane → ℝ}
    {U₀ : Plane → ℝ} (h : HasTrace p U U₀)
    (hU : ∀ s ∈ Ioo 0 S, Continuous fun x => U (s, x)) {K : Set Plane} (hK : IsCompact K) :
    MemLp U₀ p (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K : Measure Plane) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have h1 := (h K hK).eventually_lt_const (zero_lt_one : (0 : ℝ≥0∞) < 1)
  obtain ⟨s, hs1, hs⟩ := (h1.and (Ioo_mem_nhdsGT hS)).exists
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hU s hs).continuousOn
  have hm : MemLp (fun x => U (s, x)) p (volume.restrict K) :=
    MemLp.of_bound (hU s hs).aestronglyMeasurable M
      ((ae_restrict_mem hK.measurableSet).mono hM)
  have hd : MemLp (fun x => U (s, x) - U₀ x) p (volume.restrict K) :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 (hs1.trans ENNReal.one_lt_top)
  refine (hm.sub hd).ae_eq (Eventually.of_forall fun x => ?_)
  simp

private lemma locallyIntegrable_of_hasTrace {S : ℝ} (hS : 0 < S) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : HPlane → ℝ} {U₀ : Plane → ℝ} (h : HasTrace p U U₀)
    (hU : ∀ s ∈ Ioo 0 S, Continuous fun x => U (s, x)) : LocallyIntegrable U₀ volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  have : IsFiniteMeasure (volume.restrict K : Measure Plane) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (memLp_of_hasTrace hS h hU hK).integrable hp

private lemma tendsto_eLpNorm_one_of_hasTrace {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : HPlane → ℝ} {U₀ : Plane → ℝ} (h : HasTrace p U U₀)
    {K : Set Plane} (hK : IsCompact K)
    (hm : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x => U (s, x) - U₀ x) (volume.restrict K)) :
    Tendsto (fun s : ℝ => eLpNorm (fun x => U (s, x) - U₀ x) 1 (volume.restrict K))
      (𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict K : Measure Plane) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have h1 := ENNReal.Tendsto.mul_const (b := (volume.restrict K) Set.univ ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)) (h K hK) (Or.inr (by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rw [ENNReal.toReal_one, sub_nonneg, div_one]
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    rw [div_le_one (one_pos.trans_le this)]
    exact this))
  rw [zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm] with s hs
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hs

/-- Testing an `L^p_loc` trace against a continuous compactly supported function. -/
private lemma tendsto_integral_mul_of_hasTrace {S : ℝ} (hS : 0 < S) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : HPlane → ℝ} {U₀ : Plane → ℝ} (h : HasTrace p U U₀)
    (hU : ∀ s ∈ Ioo 0 S, Continuous fun x => U (s, x)) {φ : Plane → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun s => ∫ x, φ x * U (s, x)) (𝓝[>] 0) (𝓝 (∫ x, φ x * U₀ x)) := by
  have hl := locallyIntegrable_of_hasTrace hS hp h hU
  have hint : ∀ f : Plane → ℝ, LocallyIntegrable f volume →
      Integrable (fun x => φ x * f x) := fun f hf => by
    simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hφ hc
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hc
  have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 S := Ioo_mem_nhdsGT hS
  have hm : ∀ t ∈ Ioo 0 S, AEStronglyMeasurable (fun x => U (t, x) - U₀ x)
      (volume.restrict (tsupport φ)) := fun t ht =>
    ((hU t ht).aestronglyMeasurable.sub hl.aestronglyMeasurable).restrict
  have htr := tendsto_eLpNorm_one_of_hasTrace hp h hc (hIoo.mono hm)
  rw [tendsto_iff_eNorm_sub_tendsto_zero]
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) htr
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hIoo] with t ht
  rw [← integral_sub (hint _ (hU t ht).locallyIntegrable) (hint _ hl),
    eLpNorm_one_eq_lintegral_eNorm (hm t ht),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (isClosed_tsupport φ).measurableSet]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · rw [indicator_of_mem hx, ← mul_sub, eNorm_mul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM x)
  · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0]

/-! ### Slices of the connection -/

lemma continuous_slice_A {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A)
    {s : ℝ} (hs : s ∈ Ioo 0 S) (v : HPlane) : Continuous fun x => A (s, x) v :=
  (contDiff_slice_of_slab hs (contDiffOn_comp_A hA v)).continuous

private lemma continuous_slice_magField {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    Continuous fun x => magField A (s, x) :=
  (contDiff_slice_of_slab hs (contDiffOn_magField (isOpen_slab S) hA.smooth)).continuous

/-- A component of the connection is differentiable on the slab. -/
lemma differentiableAt_comp_A {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) {s : ℝ} (hs : s ∈ Ioo 0 S) (x : Plane) (v : HPlane) :
    DifferentiableAt ℝ (fun z => A z v) (s, x) :=
  ((contDiffOn_comp_A hA v).contDiffAt
    ((isOpen_slab S).mem_nhds (mem_slab_mk hs x))).differentiableAt (by simp)

/-! ### The curvature -/

/-- `∫ ψ F₁₂(s) = -∫ (∂₁ψ A₂(s) - ∂₂ψ A₁(s))`. -/
private lemma integral_mul_magField {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) {s : ℝ} (hs : s ∈ Ioo 0 S) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, ψ x * magField A (s, x) =
      (∫ x, fderiv ℝ ψ x (e 1) * A (s, x) (ex 0)) -
        ∫ x, fderiv ℝ ψ x (e 0) * A (s, x) (ex 1) := by
  have ha : ∀ k : Fin 2, ContDiff ℝ ∞ (fun x => A (s, x) (ex k)) := fun k =>
    contDiff_slice_of_slab hs (contDiffOn_comp_A hA (ex k))
  have i : ∀ k j : Fin 2,
      Integrable (fun x => ψ x * fderiv ℝ (fun x => A (s, x) (ex k)) x (e j)) := fun k j =>
    (hψ.continuous.mul (contDiff_dirD (ha k) (e j)).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  have e1 : (fun x => ψ x * magField A (s, x)) = fun x =>
      ψ x * fderiv ℝ (fun x => A (s, x) (ex 1)) x (e 0)
        - ψ x * fderiv ℝ (fun x => A (s, x) (ex 0)) x (e 1) := by
    funext x
    rw [slice_fderiv (differentiableAt_comp_A hA hs x (ex 1)),
      slice_fderiv (differentiableAt_comp_A hA hs x (ex 0)), ← mul_sub]
    rfl
  rw [e1, integral_sub (i 1 0) (i 0 1), integral_fderiv_mul_eq hψ hc (ha 0),
    integral_fderiv_mul_eq hψ hc (ha 1)]
  ring

/-- `F₀ = ∂₁a₂ - ∂₂a₁` for the difference of two sets of initial data. -/
lemma magData_sub_ae {S : ℝ} (hS : 0 < S) {A A' : HPlane → HPlane →L[ℝ] ℝ}
    {F₀ F₀' : Plane → ℝ} {a a' : Fin 2 → Plane → ℝ} {g : Fin 2 → Fin 2 → Plane → ℝ}
    (hA : IsYMHeatFlow S A) (hA' : IsYMHeatFlow S A')
    (hF : HasMagneticData S A F₀) (hF' : HasMagneticData S A' F₀')
    (hF₀ : MemLp F₀ 2 volume) (hF₀' : MemLp F₀' 2 volume)
    (ha : ∀ k, HasTrace 1 (fun z => A z (ex k)) (a k))
    (ha' : ∀ k, HasTrace 1 (fun z => A' z (ex k)) (a' k))
    (hg : ∀ j k, HasWeakDeriv univ (e j) (fun x => a k x - a' k x) (g j k)) :
    (fun x => F₀ x - F₀' x) =ᵐ[volume] fun x => g 0 1 x - g 1 0 x := by
  have hgl : ∀ j k, LocallyIntegrable (g j k) volume := fun j k =>
    locallyIntegrableOn_univ.1 (hg j k).2.1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((hF₀.sub hF₀').locallyIntegrable one_le_two) ((hgl 0 1).sub (hgl 1 0)) fun ψ hψ hc => ?_
  have hψd : ∀ j : Fin 2, Continuous (fun x => fderiv ℝ ψ x (e j)) := fun j =>
    (contDiff_dirD hψ (e j)).continuous
  have hdc : ∀ j : Fin 2, HasCompactSupport (fun x => fderiv ℝ ψ x (e j)) := fun j =>
    hc.fderiv_apply ℝ (e j)
  have hint : ∀ (φ f : Plane → ℝ), Continuous φ → HasCompactSupport φ →
      LocallyIntegrable f volume → Integrable (fun x => φ x * f x) := fun φ f hφ hφc hf => by
    simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hφ hφc
  -- traces of the connection
  have hal : ∀ k, LocallyIntegrable (a k) volume := fun k =>
    locallyIntegrable_of_hasTrace hS le_rfl (ha k) fun s hs => continuous_slice_A hA hs _
  have hal' : ∀ k, LocallyIntegrable (a' k) volume := fun k =>
    locallyIntegrable_of_hasTrace hS le_rfl (ha' k) fun s hs => continuous_slice_A hA' hs _
  have limA : ∀ j k : Fin 2, Tendsto (fun s => ∫ x, fderiv ℝ ψ x (e j) * A (s, x) (ex k))
      (𝓝[>] 0) (𝓝 (∫ x, fderiv ℝ ψ x (e j) * a k x)) := fun j k =>
    tendsto_integral_mul_of_hasTrace hS le_rfl (ha k)
      (fun s hs => continuous_slice_A hA hs _) (hψd j) (hdc j)
  have limA' : ∀ j k : Fin 2, Tendsto (fun s => ∫ x, fderiv ℝ ψ x (e j) * A' (s, x) (ex k))
      (𝓝[>] 0) (𝓝 (∫ x, fderiv ℝ ψ x (e j) * a' k x)) := fun j k =>
    tendsto_integral_mul_of_hasTrace hS le_rfl (ha' k)
      (fun s hs => continuous_slice_A hA' hs _) (hψd j) (hdc j)
  have limF := tendsto_integral_mul_of_hasTrace hS one_le_two hF.trace
    (fun s hs => continuous_slice_magField hA hs) hψ.continuous hc
  have limF' := tendsto_integral_mul_of_hasTrace hS one_le_two hF'.trace
    (fun s hs => continuous_slice_magField hA' hs) hψ.continuous hc
  have h1 : ∫ x, ψ x * F₀ x =
      (∫ x, fderiv ℝ ψ x (e 1) * a 0 x) - ∫ x, fderiv ℝ ψ x (e 0) * a 1 x := by
    refine tendsto_nhds_unique limF (((limA 1 0).sub (limA 0 1)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs using (integral_mul_magField hA hs hψ hc).symm
  have h1' : ∫ x, ψ x * F₀' x =
      (∫ x, fderiv ℝ ψ x (e 1) * a' 0 x) - ∫ x, fderiv ℝ ψ x (e 0) * a' 1 x := by
    refine tendsto_nhds_unique limF' (((limA' 1 0).sub (limA' 0 1)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs using (integral_mul_magField hA' hs hψ hc).symm
  have h2 : ∀ j k : Fin 2,
      (∫ x, fderiv ℝ ψ x (e j) * a k x) - (∫ x, fderiv ℝ ψ x (e j) * a' k x)
        = -∫ x, ψ x * g j k x := by
    intro j k
    rw [← integral_sub (hint _ _ (hψd j) (hdc j) (hal k)) (hint _ _ (hψd j) (hdc j) (hal' k))]
    simpa only [smul_eq_mul, mul_sub] using (hg j k).2.2 ψ hψ hc (subset_univ _)
  have hF₀l := hF₀.locallyIntegrable one_le_two
  have hF₀l' := hF₀'.locallyIntegrable one_le_two
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub (hint ψ _ hψ.continuous hc hF₀l) (hint ψ _ hψ.continuous hc hF₀l'),
    integral_sub (hint ψ _ hψ.continuous hc (hgl 0 1)) (hint ψ _ hψ.continuous hc (hgl 1 0)),
    h1, h1']
  linear_combination h2 1 0 - h2 0 1

/-! ### The divergence -/

/-- The weak divergence `∫ ∇ψ · A_x(s)`. -/
@[expose] noncomputable def divPairing (A : HPlane → HPlane →L[ℝ] ℝ) (ψ : Plane → ℝ) (s : ℝ) : ℝ :=
  ∫ x, (fderiv ℝ ψ x (e 0) * A (s, x) (ex 0) + fderiv ℝ ψ x (e 1) * A (s, x) (ex 1))

/-- In caloric gauge, `∂_s A_j = F_{sj}`. -/
lemma hasDerivAt_A {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A)
    (hcal : IsCaloric S A) {t : ℝ} (ht : t ∈ Ioo 0 S) (x : Plane) (j : Fin 2) :
    HasDerivAt (fun t => A (t, x) (ex j)) (curv A es (ex j) (t, x)) t := by
  have hz := mem_slab_mk ht x
  have hn := (isOpen_slab S).mem_nhds hz
  have hd := differentiableAt_comp_A hA ht x (ex j)
  have h1 := (hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).hasDerivAt
  refine h1.congr_deriv ?_
  have h0 : (fun z => A z es) =ᶠ[𝓝 (t, x)] fun _ => 0 := by
    filter_upwards [hn] with z hz using hcal z hz
  rw [curv, h0.fderiv_eq]
  simp [es]

/-- `F_{sj}` is continuous on the slab. -/
lemma continuousOn_curv_es {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A)
    (j : Fin 2) : ContinuousOn (curv A es (ex j)) (slab S) :=
  (contDiffOn_curv (isOpen_slab S) hA.smooth es (ex j)).continuousOn

/-- `F_{sj}(·, x)` is integrable on compact heat-time intervals. -/
lemma intervalIntegrable_curv_es {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) {s s' : ℝ} (hs : s ∈ Ioo 0 S) (hs' : s' ∈ Ioo 0 S) (x : Plane)
    (j : Fin 2) : IntervalIntegrable (fun t => curv A es (ex j) (t, x)) volume s' s :=
  ((continuousOn_curv_es hA j).comp (by fun_prop : Continuous fun t : ℝ => (t, x)).continuousOn
    fun _ ht => mem_slab_mk (ordConnected_Ioo.uIcc_subset hs' hs ht) x).intervalIntegrable

/-- In caloric gauge, `∫ F_{sj} ds = A_j(s) - A_j(s')`. -/
lemma integral_curv_es {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A)
    (hcal : IsCaloric S A) {s s' : ℝ} (hs : s ∈ Ioo 0 S) (hs' : s' ∈ Ioo 0 S) (x : Plane)
    (j : Fin 2) :
    ∫ t in s'..s, curv A es (ex j) (t, x) = A (s, x) (ex j) - A (s', x) (ex j) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => A (t, x) (ex j))
    (fun _ ht => hasDerivAt_A hA hcal (ordConnected_Ioo.uIcc_subset hs' hs ht) x j)
    (intervalIntegrable_curv_es hA hs hs' x j)

/-- `∫ ∇ψ · F_{sx}(t) = 0`. -/
private lemma integral_fderiv_mul_curv_es {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {t : ℝ} (ht : t ∈ Ioo 0 S) :
    ∫ x, (fderiv ℝ ψ x (e 0) * curv A es (ex 0) (t, x)
      + fderiv ℝ ψ x (e 1) * curv A es (ex 1) (t, x)) = 0 := by
  have hF : ∀ j : Fin 2, ContDiffOn ℝ ∞ (curv A es (ex j)) (slab S) := fun j =>
    contDiffOn_curv (isOpen_slab S) hA.smooth es (ex j)
  have ha : ∀ j : Fin 2, ContDiff ℝ ∞ (fun x => curv A es (ex j) (t, x)) := fun j =>
    contDiff_slice_of_slab ht (hF j)
  have i1 : ∀ j : Fin 2, Integrable (fun x => fderiv ℝ ψ x (e j) * curv A es (ex j) (t, x)) :=
    fun j => integrable_dirD_mul hψ hc (ha j).continuous.locallyIntegrable _
  have i2 : ∀ j : Fin 2, Integrable
      (fun x => ψ x * fderiv ℝ (fun x => curv A es (ex j) (t, x)) x (e j)) := fun j =>
    (hψ.continuous.mul (contDiff_dirD (ha j) (e j)).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  rw [integral_add (i1 0) (i1 1), integral_fderiv_mul_eq hψ hc (ha 0),
    integral_fderiv_mul_eq hψ hc (ha 1), ← neg_add, ← integral_add (i2 0) (i2 1), neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  have h := curv_es_div_free hA (mem_slab_mk ht x)
  rw [Fin.sum_univ_two] at h
  have hd : ∀ j : Fin 2, fderiv ℝ (fun x => curv A es (ex j) (t, x)) x (e j)
      = fderiv ℝ (curv A es (ex j)) (t, x) (ex j) := fun j =>
    slice_fderiv (((hF j).contDiffAt
      ((isOpen_slab S).mem_nhds (mem_slab_mk ht x))).differentiableAt (by simp)) j
  simp only [Pi.zero_apply, hd, ← mul_add, h, mul_zero]

/-- In caloric gauge the weak divergence does not depend on the heat time. -/
lemma divPairing_eq_of_caloric {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) (hcal : IsCaloric S A) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {s s' : ℝ} (hs : s ∈ Ioo 0 S) (hs' : s' ∈ Ioo 0 S) :
    divPairing A ψ s = divPairing A ψ s' := by
  have hsub : uIcc s' s ⊆ Ioo 0 S := ordConnected_Ioo.uIcc_subset hs' hs
  set G : ℝ → Plane → ℝ := fun t x => fderiv ℝ ψ x (e 0) * curv A es (ex 0) (t, x)
    + fderiv ℝ ψ x (e 1) * curv A es (ex 1) (t, x) with hG
  have hψd : ∀ j : Fin 2, Continuous (fun x => fderiv ℝ ψ x (e j)) := fun j =>
    (contDiff_dirD hψ (e j)).continuous
  have hGc : ContinuousOn (Function.uncurry G) (uIcc s' s ×ˢ univ) := by
    have hm : MapsTo id (uIcc s' s ×ˢ (univ : Set Plane)) (slab S) := fun q hq =>
      ⟨hsub hq.1, mem_univ _⟩
    exact (((hψd 0).comp continuous_snd).continuousOn.mul ((continuousOn_curv_es hA 0).comp
      continuousOn_id hm)).add (((hψd 1).comp continuous_snd).continuousOn.mul
      ((continuousOn_curv_es hA 1).comp continuousOn_id hm))
  have hG0 : ∀ t x, x ∉ tsupport ψ → G t x = 0 := by
    intro t x hx
    have h0 : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp [hG, h0]
  have hint : Integrable (Function.uncurry G) ((volume.restrict (uIoc s' s)).prod volume) := by
    have hQ : IsCompact (uIcc s' s ×ˢ tsupport ψ) := isCompact_uIcc.prod hc
    have h1 : IntegrableOn (Function.uncurry G) (uIcc s' s ×ˢ tsupport ψ)
        (volume.prod volume) :=
      (hGc.mono (prod_mono Subset.rfl (subset_univ _))).integrableOn_compact hQ
    have h2 : IntegrableOn (Function.uncurry G) (uIcc s' s ×ˢ univ) (volume.prod volume) := by
      refine h1.of_forall_sdiff_eq_zero (measurableSet_uIcc.prod .univ) fun q hq => ?_
      exact hG0 _ _ fun h => hq.2 ⟨hq.1.1, h⟩
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
    exact h2.mono_measure (Measure.prod_mono
      (Measure.restrict_mono_set volume uIoc_subset_uIcc) le_rfl)
  have hiA : ∀ t ∈ Ioo 0 S, Integrable (fun x => fderiv ℝ ψ x (e 0) * A (t, x) (ex 0)
      + fderiv ℝ ψ x (e 1) * A (t, x) (ex 1)) := by
    intro t ht
    have hl : ∀ j : Fin 2, LocallyIntegrable (fun x => A (t, x) (ex j)) volume := fun j =>
      (continuous_slice_A hA ht _).locallyIntegrable
    exact (integrable_dirD_mul hψ hc (hl 0) _).add (integrable_dirD_mul hψ hc (hl 1) _)
  rw [← sub_eq_zero, divPairing, divPairing, ← integral_sub (hiA s hs) (hiA s' hs')]
  have e1 : ∀ x, (fderiv ℝ ψ x (e 0) * A (s, x) (ex 0) + fderiv ℝ ψ x (e 1) * A (s, x) (ex 1))
      - (fderiv ℝ ψ x (e 0) * A (s', x) (ex 0) + fderiv ℝ ψ x (e 1) * A (s', x) (ex 1))
      = ∫ t in s'..s, G t x := by
    intro x
    have hi : ∀ j : Fin 2, IntervalIntegrable
        (fun t => fderiv ℝ ψ x (e j) * curv A es (ex j) (t, x)) volume s' s := fun j =>
      (intervalIntegrable_curv_es hA hs hs' x j).const_mul _
    rw [hG, intervalIntegral.integral_add (hi 0) (hi 1), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_curv_es hA hcal hs hs',
      integral_curv_es hA hcal hs hs']
    ring
  simp only [e1]
  rw [← intervalIntegral_integral_swap hint]
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht => ?_)
  exact integral_fderiv_mul_curv_es hA hψ hc (hsub (uIoc_subset_uIcc ht))

/-- In caloric gauge the weak divergence is that of the initial data. -/
private lemma divPairing_eq_initial {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) (hcal : IsCaloric S A) {a : Fin 2 → Plane → ℝ}
    (ha : ∀ k, HasTrace 1 (fun z => A z (ex k)) (a k)) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    divPairing A ψ s =
      (∫ x, fderiv ℝ ψ x (e 0) * a 0 x) + ∫ x, fderiv ℝ ψ x (e 1) * a 1 x := by
  have hS : 0 < S := hs.1.trans hs.2
  have hlim : ∀ k : Fin 2, Tendsto (fun t => ∫ x, fderiv ℝ ψ x (e k) * A (t, x) (ex k))
      (𝓝[>] 0) (𝓝 (∫ x, fderiv ℝ ψ x (e k) * a k x)) := fun k =>
    tendsto_integral_mul_of_hasTrace hS le_rfl (ha k)
      (fun s hs => continuous_slice_A hA hs _) (contDiff_dirD hψ (e k)).continuous
      (hc.fderiv_apply ℝ (e k))
  have hsum : Tendsto (divPairing A ψ) (𝓝[>] 0)
      (𝓝 ((∫ x, fderiv ℝ ψ x (e 0) * a 0 x) + ∫ x, fderiv ℝ ψ x (e 1) * a 1 x)) := by
    refine ((hlim 0).add (hlim 1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with t ht
    have hl : ∀ k : Fin 2, LocallyIntegrable (fun x => A (t, x) (ex k)) volume := fun k =>
      (continuous_slice_A hA ht _).locallyIntegrable
    exact (integral_add (integrable_dirD_mul hψ hc (hl 0) _)
      (integrable_dirD_mul hψ hc (hl 1) _)).symm
  have hconst : Tendsto (divPairing A ψ) (𝓝[>] 0) (𝓝 (divPairing A ψ s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with t ht
      using divPairing_eq_of_caloric hA hcal hψ hc hs ht
  exact tendsto_nhds_unique hconst hsum

/-- `div δA(s) = div (a - a')`. -/
lemma div_sub_ae {S : ℝ} {A A' : HPlane → HPlane →L[ℝ] ℝ}
    {a a' : Fin 2 → Plane → ℝ} {g : Fin 2 → Fin 2 → Plane → ℝ}
    (hA : IsYMHeatFlow S A) (hA' : IsYMHeatFlow S A') (hcal : IsCaloric S A)
    (hcal' : IsCaloric S A')
    (ha : ∀ k, HasTrace 1 (fun z => A z (ex k)) (a k))
    (ha' : ∀ k, HasTrace 1 (fun z => A' z (ex k)) (a' k))
    (hg : ∀ j k, HasWeakDeriv univ (e j) (fun x => a k x - a' k x) (g j k))
    {s : ℝ} (hs : s ∈ Ioo 0 S) :
    (fun x => ∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l))
      =ᵐ[volume] fun x => g 0 0 x + g 1 1 x := by
  have hS : 0 < S := hs.1.trans hs.2
  have hgl : ∀ j k, LocallyIntegrable (g j k) volume := fun j k =>
    locallyIntegrableOn_univ.1 (hg j k).2.1
  set d : Fin 2 → Plane → ℝ := fun k x => A (s, x) (ex k) - A' (s, x) (ex k) with hddef
  have hd : ∀ k, ContDiff ℝ ∞ (d k) := fun k =>
    (contDiff_slice_of_slab hs (contDiffOn_comp_A hA (ex k))).sub
      (contDiff_slice_of_slab hs (contDiffOn_comp_A hA' (ex k)))
  have hdiv : (fun x => ∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l))
      = fun x => fderiv ℝ (d 0) x (e 0) + fderiv ℝ (d 1) x (e 1) := by
    funext x
    rw [Fin.sum_univ_two]
    have h : ∀ k : Fin 2, fderiv ℝ (d k) x (e k)
        = fderiv ℝ (fun w => A w (ex k) - A' w (ex k)) (s, x) (ex k) := fun k =>
      slice_fderiv (f := fun w => A w (ex k) - A' w (ex k))
        ((differentiableAt_comp_A hA hs x (ex k)).sub
          (differentiableAt_comp_A hA' hs x (ex k))) k
    rw [h 0, h 1]
  rw [hdiv]
  have hdd : ∀ k : Fin 2, Continuous (fun x => fderiv ℝ (d k) x (e k)) := fun k =>
    (contDiff_dirD (hd k) (e k)).continuous
  refine ae_eq_of_integral_contDiff_smul_eq ((hdd 0).add (hdd 1)).locallyIntegrable
    ((hgl 0 0).add (hgl 1 1)) fun ψ hψ hc => ?_
  have hψd : ∀ j : Fin 2, Continuous (fun x => fderiv ℝ ψ x (e j)) := fun j =>
    (contDiff_dirD hψ (e j)).continuous
  have hdc : ∀ j : Fin 2, HasCompactSupport (fun x => fderiv ℝ ψ x (e j)) := fun j =>
    hc.fderiv_apply ℝ (e j)
  have hint : ∀ (φ f : Plane → ℝ), Continuous φ → HasCompactSupport φ →
      LocallyIntegrable f volume → Integrable (fun x => φ x * f x) := fun φ f hφ hφc hf => by
    simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hφ hφc
  have hal : ∀ k, LocallyIntegrable (a k) volume := fun k =>
    locallyIntegrable_of_hasTrace hS le_rfl (ha k) fun s hs => continuous_slice_A hA hs _
  have hal' : ∀ k, LocallyIntegrable (a' k) volume := fun k =>
    locallyIntegrable_of_hasTrace hS le_rfl (ha' k) fun s hs => continuous_slice_A hA' hs _
  have hAl : ∀ k : Fin 2, LocallyIntegrable (fun x => A (s, x) (ex k)) volume := fun k =>
    (continuous_slice_A hA hs _).locallyIntegrable
  have hAl' : ∀ k : Fin 2, LocallyIntegrable (fun x => A' (s, x) (ex k)) volume := fun k =>
    (continuous_slice_A hA' hs _).locallyIntegrable
  have h2 : ∀ k : Fin 2,
      (∫ x, fderiv ℝ ψ x (e k) * a k x) - (∫ x, fderiv ℝ ψ x (e k) * a' k x)
        = -∫ x, ψ x * g k k x := by
    intro k
    rw [← integral_sub (hint _ _ (hψd k) (hdc k) (hal k)) (hint _ _ (hψd k) (hdc k) (hal' k))]
    simpa only [smul_eq_mul, mul_sub] using (hg k k).2.2 ψ hψ hc (subset_univ _)
  have h3 : ∀ k : Fin 2, ∫ x, ψ x * fderiv ℝ (d k) x (e k)
      = -((∫ x, fderiv ℝ ψ x (e k) * A (s, x) (ex k))
          - ∫ x, fderiv ℝ ψ x (e k) * A' (s, x) (ex k)) := by
    intro k
    rw [← integral_sub (hint _ _ (hψd k) (hdc k) (hAl k)) (hint _ _ (hψd k) (hdc k) (hAl' k))]
    have := integral_fderiv_mul_eq hψ hc (hd k) (e k)
    simp only [hddef, mul_sub] at this ⊢
    rw [this, neg_neg]
  have hP : ∀ (B : HPlane → HPlane →L[ℝ] ℝ),
      (∀ k : Fin 2, LocallyIntegrable (fun x => B (s, x) (ex k)) volume) →
      divPairing B ψ s = (∫ x, fderiv ℝ ψ x (e 0) * B (s, x) (ex 0))
        + ∫ x, fderiv ℝ ψ x (e 1) * B (s, x) (ex 1) := fun B hB =>
    integral_add (hint _ _ (hψd 0) (hdc 0) (hB 0)) (hint _ _ (hψd 1) (hdc 1) (hB 1))
  have h4 := (hP A hAl).symm.trans (divPairing_eq_initial hA hcal ha hψ hc hs)
  have h4' := (hP A' hAl').symm.trans (divPairing_eq_initial hA' hcal' ha' hψ hc hs)
  simp only [smul_eq_mul, mul_add]
  rw [integral_add (hint ψ _ hψ.continuous hc (hdd 0).locallyIntegrable)
      (hint ψ _ hψ.continuous hc (hdd 1).locallyIntegrable),
    integral_add (hint ψ _ hψ.continuous hc (hgl 0 0)) (hint ψ _ hψ.continuous hc (hgl 1 1)),
    h3 0, h3 1]
  linear_combination -h4 + h4' - h2 0 - h2 1

end Magnetic.DiffConnection
