module

public import css_gwp.Caloric.MetricDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Heat.Strichartz

/-!
# Continuity of heat-time slices: general tools

The predicate `Small S d d₀` collects the two statements "`d (s₁, s₂) → 0` uniformly as
`|s₁ - s₂| → 0`" and "`d₀ s → 0` as `s → 0`". Tools: Minkowski's inequality for increments in
heat-time, Fatou's lemma for the traces at `s = 0`, and the passage to the endpoint `s = S`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public section

namespace Magnetic

/-! ### The smallness predicate -/

/-- `d s₁ s₂ → 0` uniformly on `(0, S]` as `|s₁ - s₂| → 0`, and `d₀ s → 0` as `s → 0`. -/
def Small (S : ℝ) (d : ℝ → ℝ → ℝ≥0∞) (d0 : ℝ → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > (0 : ℝ),
    (∀ s₁ ∈ Ioc 0 S, ∀ s₂ ∈ Ioc 0 S, |s₁ - s₂| < δ → d s₁ s₂ ≤ ε) ∧
    (∀ s ∈ Ioc 0 S, s < δ → d0 s ≤ ε)

theorem Small.mono {S : ℝ} {d d' : ℝ → ℝ → ℝ≥0∞} {d0 d0' : ℝ → ℝ≥0∞} (h : Small S d' d0')
    (h1 : ∀ s₁ ∈ Ioc 0 S, ∀ s₂ ∈ Ioc 0 S, d s₁ s₂ ≤ d' s₁ s₂)
    (h2 : ∀ s ∈ Ioc 0 S, d0 s ≤ d0' s) : Small S d d0 := by
  intro ε hε
  obtain ⟨δ, hδ, ha, hb⟩ := h ε hε
  exact ⟨δ, hδ, fun s₁ h₁ s₂ h₂ hd => (h1 s₁ h₁ s₂ h₂).trans (ha s₁ h₁ s₂ h₂ hd),
    fun s hs hd => (h2 s hs).trans (hb s hs hd)⟩

theorem Small.add {S : ℝ} {d d' : ℝ → ℝ → ℝ≥0∞} {d0 d0' : ℝ → ℝ≥0∞} (h : Small S d d0)
    (h' : Small S d' d0') :
    Small S (fun s₁ s₂ => d s₁ s₂ + d' s₁ s₂) (fun s => d0 s + d0' s) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, ha, hb⟩ := h _ hε2
  obtain ⟨δ', hδ', ha', hb'⟩ := h' _ hε2
  refine ⟨min δ δ', lt_min hδ hδ', fun s₁ h₁ s₂ h₂ hd => ?_, fun s hs hd => ?_⟩
  · exact (add_le_add (ha s₁ h₁ s₂ h₂ (hd.trans_le (min_le_left _ _)))
      (ha' s₁ h₁ s₂ h₂ (hd.trans_le (min_le_right _ _)))).trans_eq (ENNReal.add_halves ε)
  · exact (add_le_add (hb s hs (hd.trans_le (min_le_left _ _)))
      (hb' s hs (hd.trans_le (min_le_right _ _)))).trans_eq (ENNReal.add_halves ε)

theorem Small.zero (S : ℝ) : Small S (fun _ _ => 0) (fun _ => 0) :=
  fun _ _ => ⟨1, one_pos, fun _ _ _ _ _ => zero_le, fun _ _ _ => zero_le⟩

theorem Small.sum {ι : Type*} (t : Finset ι) {S : ℝ} {d : ι → ℝ → ℝ → ℝ≥0∞}
    {d0 : ι → ℝ → ℝ≥0∞} (h : ∀ i ∈ t, Small S (d i) (d0 i)) :
    Small S (fun s₁ s₂ => ∑ i ∈ t, d i s₁ s₂) (fun s => ∑ i ∈ t, d0 i s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Small.zero S
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Small.const_mul {S : ℝ} {d : ℝ → ℝ → ℝ≥0∞} {d0 : ℝ → ℝ≥0∞} (h : Small S d d0) (C : ℝ≥0) :
    Small S (fun s₁ s₂ => C * d s₁ s₂) (fun s => C * d0 s) := by
  intro ε hε
  have hC : (C : ℝ≥0∞) + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩
  have hε' : 0 < ε / (C + 1) := ENNReal.div_pos hε.ne' hC
  obtain ⟨δ, hδ, ha, hb⟩ := h _ hε'
  have key : ∀ a : ℝ≥0∞, a ≤ ε / (C + 1) → C * a ≤ ε := fun a ha => by
    refine (mul_le_mul' (le_self_add : (C : ℝ≥0∞) ≤ C + 1) ha).trans ?_
    exact ENNReal.mul_div_le
  exact ⟨δ, hδ, fun s₁ h₁ s₂ h₂ hd => key _ (ha s₁ h₁ s₂ h₂ hd),
    fun s hs hd => key _ (hb s hs hd)⟩

/-! ### Short intervals -/

/-- The integral of an integrable function over a short interval is small. -/
theorem exists_setLIntegral_Ioo_le {S : ℝ} {g : ℝ → ℝ≥0∞} (hg : ∫⁻ r in Ioo 0 S, g r ≠ ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ s₁ s₂, 0 ≤ s₁ → s₂ ≤ S → s₂ - s₁ < δ →
      ∫⁻ r in Ioo s₁ s₂, g r ≤ ε := by
  obtain ⟨η, hη, h⟩ := exists_pos_setLIntegral_lt_of_measure_lt hg hε.ne'
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
  have hδ0' : (0 : ℝ) < δ := by exact_mod_cast (ENNReal.coe_pos.1 hδ0)
  refine ⟨δ, hδ0', fun s₁ s₂ h₁ h₂ hd => ?_⟩
  have hsub : Ioo s₁ s₂ ⊆ Ioo 0 S := Ioo_subset_Ioo h₁ h₂
  have hm : (volume.restrict (Ioo 0 S)) (Ioo s₁ s₂) < η := by
    refine lt_of_le_of_lt (Measure.restrict_apply_le _ _) (lt_of_le_of_lt ?_ hδ)
    rw [Real.volume_Ioo, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hd.le
  have := (h _ hm).le
  rwa [Measure.restrict_restrict_of_subset hsub] at this

/-! ### Balls and Fatou -/

/-- A norm over the plane is bounded by the bounds on all balls. -/
theorem eLpNorm_le_of_forall_ball {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    {p M : ℝ≥0∞}
    (h : ∀ n : ℕ, eLpNorm f p (volume.restrict (Metric.closedBall 0 n)) ≤ M) :
    eLpNorm f p volume ≤ M := by
  have hm : ∀ n : ℕ, MeasurableSet (Metric.closedBall (0 : Plane) n) := fun n =>
    Metric.isClosed_closedBall.measurableSet
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (f := fun n : ℕ => (Metric.closedBall (0 : Plane) n).indicator f)
    (fun n => hf.indicator (hm n)) f hf (Eventually.of_forall fun x => ?_)).trans ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
    rw [indicator_of_mem]
    rw [mem_closedBall_zero_iff]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  · refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hm n).nullMeasurableSet]
    exact h n

/-- Fatou's lemma for a trace at `s = 0`: bounds for the distance to the slices `U(s)` pass to
the distance to the trace. -/
theorem eLpNorm_sub_trace_le {T : ℝ} (hT : 0 < T) {U : HPlane → ℂ}
    (hc : ∀ s ∈ Ioo 0 T, Continuous fun x : Plane => U (s, x)) {U0 : Plane → ℂ}
    (hU0 : AEStronglyMeasurable U0 volume) {q p M : ℝ≥0∞} (hq : 1 ≤ q) (htr : HasTrace q U U0)
    {V : Plane → ℂ} (hV : AEStronglyMeasurable V volume)
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), eLpNorm (fun x => V x - U (s, x)) p volume ≤ M) :
    eLpNorm (fun x => V x - U0 x) p volume ≤ M := by
  refine eLpNorm_le_of_forall_ball (hV.sub hU0) fun n => ?_
  set K := Metric.closedBall (0 : Plane) n with hK
  set t : ℕ → ℝ := fun m => T / (m + 2) with ht
  have htmem : ∀ m, t m ∈ Ioo 0 T := fun m => by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    refine ⟨div_pos hT (by positivity), ?_⟩
    rw [ht]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have htlim : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => (htmem m).1⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hUm : ∀ m, AEStronglyMeasurable (fun x => U (t m, x)) (volume.restrict K) := fun m =>
    (hc _ (htmem m)).aestronglyMeasurable
  have h1 : TendstoInMeasure (volume.restrict K) (fun m x => U (t m, x)) atTop U0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le hq).ne'
      ((htr K (isCompact_closedBall _ _)).comp htlim)
  obtain ⟨ns, hns, hae⟩ := h1.exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun i x => V x - U (t (ns i), x))
    (fun i => hV.restrict.sub (hUm _)) (fun x => V x - U0 x) (hV.sub hU0).restrict ?_).trans ?_
  · filter_upwards [hae] with x hx
    exact tendsto_const_nhds.sub hx
  · refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [(htlim.comp hns.tendsto_atTop).eventually h] with i hi
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hi

/-! ### From bounds below `S` to the two statements -/

/-- `‖U(s₂) - U(s₁)‖_p → 0` as `s₂ - s₁ → 0`, uniformly for `0 < s₁ ≤ s₂ < S`. -/
def SliceCont (S : ℝ) (p : ℝ≥0∞) (U : HPlane → ℂ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > (0 : ℝ), ∀ s₁ s₂, 0 < s₁ → s₁ ≤ s₂ → s₂ < S → s₂ - s₁ < δ →
    eLpNorm (fun x : Plane => U (s₂, x) - U (s₁, x)) p volume ≤ ε

theorem SliceCont.small {S T p q} {U : HPlane → ℂ} {U0 : Plane → ℂ} (h : SliceCont S p U)
    (hS : 0 < S) (hST : S < T) (hU : ContinuousOn U (slab T))
    (hU0 : AEStronglyMeasurable U0 volume) (hq : 1 ≤ q) (htr : HasTrace q U U0) :
    Small S (fun s₁ s₂ => eLpNorm (fun x : Plane => U (s₁, x) - U (s₂, x)) p volume)
      (fun s => eLpNorm (fun x : Plane => U (s, x) - U0 x) p volume) := by
  have hslice : ∀ s ∈ Ioo 0 T, Continuous fun x : Plane => U (s, x) := fun s hs =>
    continuous_slice_of_continuousOn_slab hU hs
  have hmemT : ∀ s ∈ Ioc 0 S, s ∈ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt hST⟩
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  have key : ∀ s₁ ∈ Ioc 0 S, ∀ s₂ ∈ Ioc 0 S, s₁ ≤ s₂ → s₂ - s₁ < δ →
      eLpNorm (fun x : Plane => U (s₂, x) - U (s₁, x)) p volume ≤ ε := by
    intro s₁ h₁ s₂ h₂ h12 hlt
    rcases h₂.2.lt_or_eq with h2S | h2S
    · exact hd s₁ s₂ h₁.1 h12 h2S hlt
    rcases h12.lt_or_eq with h12 | h12
    swap
    · subst h12
      simp
    set t : ℕ → ℝ := fun m => s₂ - (s₂ - s₁) / (m + 2) with ht
    have htm : ∀ m, s₁ < t m ∧ t m < s₂ := fun m => by
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      have h3 : 0 < (s₂ - s₁) / (m + 2) := div_pos (sub_pos.2 h12) (by positivity)
      have h4 : (s₂ - s₁) / (m + 2) < s₂ - s₁ :=
        (div_lt_iff₀ (by positivity)).2 (by nlinarith)
      simp only [ht]
      constructor <;> linarith
    have htlim : Tendsto t atTop (𝓝 s₂) := by
      have : Tendsto (fun m : ℕ => (s₂ - s₁) / (m + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub this
    have ht0 : ∀ m, t m ∈ Ioo 0 T := fun m =>
      ⟨h₁.1.trans (htm m).1, (htm m).2.trans (hmemT s₂ h₂).2⟩
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun m x => U (t m, x) - U (s₁, x))
      (fun m => ((hslice _ (ht0 m)).sub (hslice _ (hmemT s₁ h₁))).aestronglyMeasurable)
      (fun x => U (s₂, x) - U (s₁, x))
      ((hslice _ (hmemT s₂ h₂)).sub (hslice _ (hmemT s₁ h₁))).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)).trans ?_
    · have hz : ((s₂, x) : HPlane) ∈ slab T := mem_slab.2 (hmemT s₂ h₂)
      have hcont : ContinuousAt (fun r : ℝ => U (r, x)) s₂ :=
        ContinuousAt.comp (g := U) (f := fun r : ℝ => (r, x))
          (hU.continuousAt ((isOpen_slab T).mem_nhds hz))
          (Continuous.prodMk_left x).continuousAt
      exact (hcont.tendsto.comp htlim).sub tendsto_const_nhds
    · refine liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_)
      refine hd s₁ (t m) h₁.1 (htm m).1.le (h2S ▸ (htm m).2) ?_
      linarith [(htm m).2]
  refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ hlt => ?_, fun s hs hlt => ?_⟩
  · have h3 := abs_lt.1 hlt
    dsimp only
    rcases le_total s₁ s₂ with h12 | h12
    · change eLpNorm ((fun x => U (s₁, x)) - fun x => U (s₂, x)) p volume ≤ ε
      rw [eLpNorm_sub_comm]
      exact key s₁ h₁ s₂ h₂ h12 (by linarith)
    · exact key s₂ h₂ s₁ h₁ h12 (by linarith)
  · refine eLpNorm_sub_trace_le (hS.trans hST) hslice hU0 hq htr
      (hslice _ (hmemT s hs)).aestronglyMeasurable ?_
    filter_upwards [Ioo_mem_nhdsGT hs.1] with r hr
    have hr' : r ∈ Ioc 0 S := ⟨hr.1, hr.2.le.trans hs.2⟩
    exact key r hr' s hs hr.2.le (by linarith [hr.1])

/-! ### Increments in heat-time -/

/-- Minkowski's inequality for the increment of a function with `∂_s U = W`. -/
theorem eLpNorm_increment_le_lintegral {S T : ℝ} (hST : S < T) {U W : HPlane → ℂ}
    (hU : ContinuousOn U (slab T)) (hW : ContinuousOn W (slab T))
    (hd : ∀ s ∈ Ioo 0 S, ∀ x : Plane, HasDerivAt (fun r => U (r, x)) (W (s, x)) s)
    {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ⊤) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h12 : s₁ ≤ s₂)
    (h₂ : s₂ < S) :
    eLpNorm (fun x : Plane => U (s₂, x) - U (s₁, x)) p volume ≤
      ∫⁻ r in Ioo s₁ s₂, eLpNorm (fun x : Plane => W (r, x)) p volume := by
  have hsub : Ioo s₁ s₂ ⊆ Ioo 0 T := Ioo_subset_Ioo h₁.le (h₂.trans hST).le
  have hsl : ∀ s ∈ Ioo 0 T, Continuous fun x : Plane => U (s, x) := fun s hs =>
    continuous_slice_of_continuousOn_slab hU hs
  have hg : Continuous fun x : Plane => U (s₂, x) - U (s₁, x) :=
    (hsl _ ⟨h₁.trans_le h12, h₂.trans hST⟩).sub (hsl _ ⟨h₁, h12.trans_lt (h₂.trans hST)⟩)
  have hpt : ∀ x : Plane, ‖U (s₂, x) - U (s₁, x)‖ₑ ≤ ∫⁻ r in Ioo s₁ s₂, ‖W (r, x)‖ₑ := by
    intro x
    have hint : IntervalIntegrable (fun r => W (r, x)) volume s₁ s₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h12]
      refine hW.comp (Continuous.prodMk_left x).continuousOn fun r hr => ?_
      exact mem_slab.2 ⟨h₁.trans_le hr.1, hr.2.trans_lt (h₂.trans hST)⟩
    have h3 : ∫ r in s₁..s₂, W (r, x) = U (s₂, x) - U (s₁, x) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => U (r, x))
        (fun r hr => ?_) hint
      rw [uIcc_of_le h12] at hr
      exact hd r ⟨h₁.trans_le hr.1, hr.2.trans_lt h₂⟩ x
    rw [← h3, intervalIntegral.integral_of_le h12, integral_Ioc_eq_integral_Ioo]
    exact eNorm_integral_le_lintegral_eNorm _
  refine eLpNorm_le_of_forall_ball hg.aestronglyMeasurable fun n => ?_
  set K := Metric.closedBall (0 : Plane) n with hK
  have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_lt_top.ne
  have hmem : MemLp (fun x : Plane => U (s₂, x) - U (s₁, x)) p (volume.restrict K) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) n).exists_bound_of_continuousOn
      hg.continuousOn
    exact MemLp.of_bound hg.aestronglyMeasurable C (ae_restrict_of_forall_mem hKm hC)
  have hjoint : AEMeasurable (fun q : ℝ × Plane => ‖W (q.1, q.2)‖ₑ)
      ((volume.restrict (Ioo s₁ s₂)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hW.mono (prod_mono hsub (subset_univ K))).aestronglyMeasurable
      (measurableSet_Ioo.prod hKm)).eNorm
  refine (Heat.eLpNorm_le_lintegral_eLpNorm (ν := volume.restrict (Ioo s₁ s₂))
    (W := fun r x => W (r, x)) hp hp' hmem hjoint ?_
    (Eventually.of_forall hpt)).trans (lintegral_mono fun r => ?_)
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_
    exact (continuous_slice_of_continuousOn_slab hW (hsub hr)).aestronglyMeasurable
  · exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- An integrable bound for `‖∂_s U‖_p` gives uniform continuity of the slices. -/
theorem sliceCont_of_deriv {S T : ℝ} (hST : S < T) {U W : HPlane → ℂ}
    (hU : ContinuousOn U (slab T)) (hW : ContinuousOn W (slab T))
    (hd : ∀ s ∈ Ioo 0 S, ∀ x : Plane, HasDerivAt (fun r => U (r, x)) (W (s, x)) s)
    {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ⊤) {g : ℝ → ℝ≥0∞} (hg : ∫⁻ r in Ioo 0 S, g r ≠ ⊤)
    (hb : ∀ r ∈ Ioo 0 S, eLpNorm (fun x : Plane => W (r, x)) p volume ≤ g r) :
    SliceCont S p U := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_setLIntegral_Ioo_le hg hε
  refine ⟨δ, hδ, fun s₁ s₂ h₁ h12 h₂ hlt => ?_⟩
  refine (eLpNorm_increment_le_lintegral hST hU hW hd hp hp' h₁ h12 h₂).trans ?_
  refine (setLIntegral_mono' measurableSet_Ioo fun r hr => hb r ?_).trans
    (h s₁ s₂ h₁.le h₂.le hlt)
  exact ⟨h₁.trans hr.1, hr.2.trans h₂⟩

/-- `∫₀^S C r^{-a} dr < ∞` for `a < 1`. -/
theorem lintegral_const_mul_rpow_ne_top {S : ℝ} (hS : 0 ≤ S) {a : ℝ} (ha : a < 1) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) : ∫⁻ r in Ioo 0 S, C * ENNReal.ofReal (r ^ (-a)) ≠ ⊤ := by
  rw [lintegral_const_mul' _ _ hC]
  refine ENNReal.mul_ne_top hC ?_
  have h1 : IntegrableOn (fun r : ℝ => r ^ (-a)) (Ioo 0 S) := by
    have h2 : IntervalIntegrable (fun r : ℝ => r ^ (-a)) volume 0 S :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hS).1 h2
  exact h1.lintegral_lt_top.ne

end Magnetic
