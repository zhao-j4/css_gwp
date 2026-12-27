module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Parabolic.DiffConnection.Basic
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.YangMillsHeatFlow
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Heat.Strichartz
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounds for the difference of two connections in caloric gauge

For two solutions `A`, `A'` of the abelian Yang–Mills heat flow in caloric gauge, the difference
`δA(s) = A(s) - A'(s)` is controlled in terms of the difference of the initial data.

## Main statements

* `diff_connection_bounds`: the initial magnetic fields are controlled by the derivatives of the
  difference of the initial connections, `δA(s)` is bounded in `L⁴`, and `div δA(s)` is bounded
  in `L²`.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open HelmholtzTransport DiffConnection

/-! ### The `L⁴` bound -/

/-- `‖F_{sk}(t) - F'_{sk}(t)‖₄ ≤ 2 t^{-3/4} ‖F₀ - F₀'‖₂`. -/
private lemma eLpNorm_curv_es_sub_le {S : ℝ} {A A' : HPlane → HPlane →L[ℝ] ℝ}
    {F₀ F₀' : Plane → ℝ} (hA : IsYMHeatFlow S A) (hA' : IsYMHeatFlow S A')
    (hF : HasMagneticData S A F₀) (hF' : HasMagneticData S A' F₀')
    (hF₀ : MemLp F₀ 2 volume) (hF₀' : MemLp F₀' 2 volume) {t : ℝ} (ht : t ∈ Ioo 0 S)
    (k : Fin 2) :
    eLpNorm (fun x => curv A es (ex k) (t, x) - curv A' es (ex k) (t, x)) 4 volume ≤
      ENNReal.ofReal (2 * t ^ (-(3 / 4) : ℝ)) * eLpNorm (fun x => F₀ x - F₀' x) 2 volume := by
  set f : Plane → ℝ := fun x => F₀ x - F₀' x with hfdef
  have hf : MemLp f 2 volume := hF₀.sub hF₀'
  have hheat : (fun x => magField A (t, x) - magField A' (t, x)) = heat t f := by
    funext x
    rw [magField_eq_heat hA hF hF₀ ht, magField_eq_heat hA' hF' hF₀' ht]
    have hi : ∀ F : Plane → ℝ, MemLp F 2 volume →
        Integrable (fun y => heatKernel t (x - y) • F y) := fun F hFm =>
      Heat.integrable_heatKernel_smul (Heat.heatAdm_of_memLp one_le_two hFm) ht.1 x
    simp only [heat, hfdef]
    rw [← integral_sub (hi F₀ hF₀) (hi F₀' hF₀')]
    simp only [smul_sub]
  have hd : ∀ (B : HPlane → HPlane →L[ℝ] ℝ), IsYMHeatFlow S B → ∀ x : Plane,
      DifferentiableAt ℝ (magField B) (t, x) := fun B hB x =>
    ((contDiffOn_magField (isOpen_slab S) hB.smooth).contDiffAt
      ((isOpen_slab S).mem_nhds (mem_slab_mk ht x))).differentiableAt (by simp)
  have hsl : ∀ (l : Fin 2) (x : Plane),
      fderiv ℝ (magField A) (t, x) (ex l) - fderiv ℝ (magField A') (t, x) (ex l)
        = fderiv ℝ (heat t f) x (e l) := by
    intro l x
    rw [← hheat, ← slice_fderiv (hd A hA x), ← slice_fderiv (hd A' hA' x),
      fderiv_fun_sub (slice_hasFDerivAt (hd A hA x)).differentiableAt
        (slice_hasFDerivAt (hd A' hA' x)).differentiableAt]
    rfl
  have key : ∀ l : Fin 2, eLpNorm (fun x => fderiv ℝ (heat t f) x (e l)) 4 volume ≤
      ENNReal.ofReal (2 * t ^ (-(3 / 4) : ℝ)) * eLpNorm f 2 volume := by
    intro l
    refine (Heat.eLpNorm_fderiv_heat_le hf.aestronglyMeasurable ht.1 one_le_two (by norm_num) l).trans_eq ?_
    congr 4
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv]
    norm_num
  fin_cases k
  · have h : (fun x => curv A es (ex 0) (t, x) - curv A' es (ex 0) (t, x))
        = -fun x => fderiv ℝ (heat t f) x (e 1) := by
      funext x
      rw [curv_es_ex_zero hA (mem_slab_mk ht x), curv_es_ex_zero hA' (mem_slab_mk ht x),
        Pi.neg_apply, ← hsl]
      ring
    change eLpNorm (fun x => curv A es (ex 0) (t, x) - curv A' es (ex 0) (t, x)) 4 volume ≤ _
    rw [h, eLpNorm_neg]
    exact key 1
  · have h : (fun x => curv A es (ex 1) (t, x) - curv A' es (ex 1) (t, x))
        = fun x => fderiv ℝ (heat t f) x (e 0) := by
      funext x
      rw [curv_es_ex_one hA (mem_slab_mk ht x), curv_es_ex_one hA' (mem_slab_mk ht x), hsl]
    change eLpNorm (fun x => curv A es (ex 1) (t, x) - curv A' es (ex 1) (t, x)) 4 volume ≤ _
    rw [h]
    exact key 0

private lemma lintegral_rpow_neg_le {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ∫⁻ t in Ioc r s, ENNReal.ofReal (2 * t ^ (-(3 / 4) : ℝ))
      ≤ ENNReal.ofReal (8 * s ^ (1 / 4 : ℝ)) := by
  have hs : 0 ≤ s := hr.trans hrs
  have hint : IntegrableOn (fun t : ℝ => 2 * t ^ (-(3 / 4) : ℝ)) (Ioc 0 s) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s)
      (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul 2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).1 h
  refine (lintegral_mono_set (Ioc_subset_Ioc_left hr)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      mul_nonneg zero_le_two (Real.rpow_nonneg ht.1.le _)),
    ← intervalIntegral.integral_of_le hs, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [show (-(3 / 4) : ℝ) + 1 = 1 / 4 by norm_num, Real.zero_rpow (by norm_num)]
  ring

/-- `‖δA_k(s) - δA_k(r)‖_{L⁴(K)} ≤ 8 s^{1/4} ‖F₀ - F₀'‖₂`, by Minkowski's inequality. -/
private lemma eLpNorm_increment_le {S : ℝ} {A A' : HPlane → HPlane →L[ℝ] ℝ}
    {F₀ F₀' : Plane → ℝ} (hA : IsYMHeatFlow S A) (hA' : IsYMHeatFlow S A')
    (hcal : IsCaloric S A) (hcal' : IsCaloric S A')
    (hF : HasMagneticData S A F₀) (hF' : HasMagneticData S A' F₀')
    (hF₀ : MemLp F₀ 2 volume) (hF₀' : MemLp F₀' 2 volume) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hsS : s < S) (k : Fin 2) {K : Set Plane} (hK : IsCompact K) :
    eLpNorm (fun x => (A (s, x) (ex k) - A' (s, x) (ex k))
        - (A (r, x) (ex k) - A' (r, x) (ex k))) 4 (volume.restrict K) ≤
      ENNReal.ofReal (8 * s ^ (1 / 4 : ℝ)) * eLpNorm (fun x => F₀ x - F₀' x) 2 volume := by
  have : IsFiniteMeasure (volume.restrict K : Measure Plane) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hs : s ∈ Ioo 0 S := ⟨hr.trans_le hrs, hsS⟩
  have hrm : r ∈ Ioo 0 S := ⟨hr, hrs.trans_lt hsS⟩
  have hsub : Ioc r s ⊆ Ioo 0 S := fun t ht => ⟨hr.trans ht.1, ht.2.trans_lt hsS⟩
  set W : ℝ → Plane → ℝ := fun t x =>
    curv A es (ex k) (t, x) - curv A' es (ex k) (t, x) with hW
  have hWc : ContinuousOn (Function.uncurry W) (slab S) :=
    (continuousOn_curv_es hA k).sub (continuousOn_curv_es hA' k)
  have hcont : Continuous (fun x => (A (s, x) (ex k) - A' (s, x) (ex k))
      - (A (r, x) (ex k) - A' (r, x) (ex k))) :=
    ((continuous_slice_A hA hs _).sub (continuous_slice_A hA' hs _)).sub
      ((continuous_slice_A hA hrm _).sub (continuous_slice_A hA' hrm _))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have h := Heat.eLpNorm_le_lintegral_eLpNorm (μ := volume.restrict K)
    (ν := volume.restrict (Ioc r s))
    (f := fun x => (A (s, x) (ex k) - A' (s, x) (ex k))
      - (A (r, x) (ex k) - A' (r, x) (ex k)))
    (W := W) (p := 4) (by norm_num) (by norm_num)
    (MemLp.of_bound hcont.aestronglyMeasurable M ((ae_restrict_mem hK.measurableSet).mono hM))
    (by
      have h := (hWc.mono (prod_mono hsub (subset_univ K))).aestronglyMeasurable
        (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Ioc.prod hK.measurableSet)
      rw [← Measure.prod_restrict] at h
      exact h.eNorm)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      ((hWc.comp_continuous (by fun_prop : Continuous fun x : Plane => (t, x))
        fun x => mem_slab_mk (hsub ht) x).aestronglyMeasurable))
    (Eventually.of_forall fun x => by
      have e1 : (A (s, x) (ex k) - A' (s, x) (ex k)) - (A (r, x) (ex k) - A' (r, x) (ex k))
          = ∫ t in Ioc r s, W t x := by
        rw [← intervalIntegral.integral_of_le hrs, hW,
          intervalIntegral.integral_sub (intervalIntegrable_curv_es hA hs hrm x k)
            (intervalIntegrable_curv_es hA' hs hrm x k),
          integral_curv_es hA hcal hs hrm, integral_curv_es hA' hcal' hs hrm]
        ring
      rw [e1]
      exact eNorm_integral_le_lintegral_eNorm _)
  refine h.trans ?_
  refine (lintegral_mono_ae (g := fun t => ENNReal.ofReal (2 * t ^ (-(3 / 4) : ℝ))
    * eLpNorm (fun x => F₀ x - F₀' x) 2 volume)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)).trans ?_
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_curv_es_sub_le hA hA' hF hF' hF₀ hF₀' (hsub ht) k)
  · have h2 : eLpNorm (fun x => F₀ x - F₀' x) 2 volume ≠ ⊤ :=
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 (hF₀.sub hF₀')).ne
    rw [lintegral_mul_const' _ _ h2]
    gcongr
    exact lintegral_rpow_neg_le hr.le hrs

/-- `‖δA_k(s) - (a_k - a'_k)‖_{L⁴(K)} ≤ 8 s^{1/4} ‖F₀ - F₀'‖₂`. -/
private lemma eLpNorm_sub_initial_restrict_le {S : ℝ} {A A' : HPlane → HPlane →L[ℝ] ℝ}
    {F₀ F₀' : Plane → ℝ} {a a' : Fin 2 → Plane → ℝ}
    (hA : IsYMHeatFlow S A) (hA' : IsYMHeatFlow S A')
    (hcal : IsCaloric S A) (hcal' : IsCaloric S A')
    (hF : HasMagneticData S A F₀) (hF' : HasMagneticData S A' F₀')
    (hF₀ : MemLp F₀ 2 volume) (hF₀' : MemLp F₀' 2 volume)
    (ha : ∀ k, HasTrace 1 (fun z => A z (ex k)) (a k))
    (ha' : ∀ k, HasTrace 1 (fun z => A' z (ex k)) (a' k))
    {s : ℝ} (hs : s ∈ Ioo 0 S) (k : Fin 2) {K : Set Plane} (hK : IsCompact K) :
    eLpNorm (fun x => (A (s, x) (ex k) - A' (s, x) (ex k)) - (a k x - a' k x)) 4
        (volume.restrict K) ≤
      ENNReal.ofReal (8 * s ^ (1 / 4 : ℝ)) * eLpNorm (fun x => F₀ x - F₀' x) 2 volume := by
  have hS : 0 < S := hs.1.trans hs.2
  have : IsFiniteMeasure (volume.restrict K : Measure Plane) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  set d : ℝ → Plane → ℝ := fun r x => A (r, x) (ex k) - A' (r, x) (ex k) with hd
  have hdc : ∀ r ∈ Ioo 0 S, Continuous (d r) := fun r hr =>
    (continuous_slice_A hA hr _).sub (continuous_slice_A hA' hr _)
  have htr : HasTrace 1 (fun z => A z (ex k) - A' z (ex k)) (fun x => a k x - a' k x) := by
    intro K hK
    have h := (ha k K hK).add (ha' k K hK)
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with r hr
    have h1 : AEStronglyMeasurable (fun x => A (r, x) (ex k) - a k x) (volume.restrict K) :=
      (continuous_slice_A hA hr _).aestronglyMeasurable.sub
        (memLp_of_hasTrace hS (ha k) (fun s hs => continuous_slice_A hA hs _) hK).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x => A' (r, x) (ex k) - a' k x) (volume.restrict K) :=
      (continuous_slice_A hA' hr _).aestronglyMeasurable.sub
        (memLp_of_hasTrace hS (ha' k) (fun s hs => continuous_slice_A hA' hs _) hK).aestronglyMeasurable
    have e1 : (fun x => (A (r, x) (ex k) - A' (r, x) (ex k)) - (a k x - a' k x))
        = (fun x => A (r, x) (ex k) - a k x) - fun x => A' (r, x) (ex k) - a' k x := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [e1]
    exact eLpNorm_sub_le le_rfl
  have hal : AEStronglyMeasurable (fun x => a k x - a' k x) (volume.restrict K) :=
    (memLp_of_hasTrace hS htr hdc hK).aestronglyMeasurable
  -- a sequence of heat times along which `δA` converges almost everywhere
  set r : ℕ → ℝ := fun n => s / (n + 2) with hr
  have hr0 : ∀ n, 0 < r n := fun n => div_pos hs.1 (by positivity)
  have hrs : ∀ n, r n ≤ s := fun n =>
    div_le_self hs.1.le (by have := n.cast_nonneg (α := ℝ); linarith)
  have hrS : ∀ n, r n ∈ Ioo 0 S := fun n => ⟨hr0 n, (hrs n).trans_lt hs.2⟩
  have hrlim : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hr0⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hmeas : TendstoInMeasure (volume.restrict K) (fun n => d (r n)) atTop
      (fun x => a k x - a' k x) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    exact (htr K hK).comp hrlim
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hlim : ∀ᵐ x ∂(volume.restrict K),
      Tendsto (fun n => d s x - d (r (ns n)) x) atTop (𝓝 (d s x - (a k x - a' k x))) :=
    hae.mono fun x hx => tendsto_const_nhds.sub hx
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (f := fun n x => d s x - d (r (ns n)) x)
    (fun n => ((hdc s hs).sub (hdc _ (hrS (ns n)))).aestronglyMeasurable) _
    ((hdc s hs).aestronglyMeasurable.sub hal) hlim).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
  exact eLpNorm_increment_le hA hA' hcal hcal' hF hF' hF₀ hF₀' (hr0 _) (hrs _) hs.2 k hK

/-- `‖δA_k(s)‖₄ ≤ ‖a_k - a'_k‖₄ + 8 s^{1/4} ‖F₀ - F₀'‖₂`. -/
private lemma eLpNorm_four_le {S : ℝ} {A A' : HPlane → HPlane →L[ℝ] ℝ}
    {F₀ F₀' : Plane → ℝ} {a a' : Fin 2 → Plane → ℝ} {g : Fin 2 → Fin 2 → Plane → ℝ}
    (hA : IsYMHeatFlow S A) (hA' : IsYMHeatFlow S A')
    (hcal : IsCaloric S A) (hcal' : IsCaloric S A')
    (hF : HasMagneticData S A F₀) (hF' : HasMagneticData S A' F₀')
    (hF₀ : MemLp F₀ 2 volume) (hF₀' : MemLp F₀' 2 volume)
    (ha : ∀ k, HasTrace 1 (fun z => A z (ex k)) (a k))
    (ha' : ∀ k, HasTrace 1 (fun z => A' z (ex k)) (a' k))
    (hg : ∀ j k, HasWeakDeriv univ (e j) (fun x => a k x - a' k x) (g j k))
    {s : ℝ} (hs : s ∈ Ioo 0 S) (k : Fin 2) :
    eLpNorm (fun x => A (s, x) (ex k) - A' (s, x) (ex k)) 4 volume ≤
      eLpNorm (fun x => a k x - a' k x) 4 volume +
        ENNReal.ofReal (8 * s ^ (1 / 4 : ℝ)) * eLpNorm (fun x => F₀ x - F₀' x) 2 volume := by
  set h : Plane → ℝ := fun x => (A (s, x) (ex k) - A' (s, x) (ex k)) - (a k x - a' k x) with hh
  have ham : AEStronglyMeasurable (fun x => a k x - a' k x) volume :=
    (locallyIntegrableOn_univ.1 (hg 0 k).1).aestronglyMeasurable
  have hm : AEStronglyMeasurable h volume :=
    ((continuous_slice_A hA hs _).sub (continuous_slice_A hA' hs _)).aestronglyMeasurable.sub ham
  have hbound : eLpNorm h 4 volume ≤
      ENNReal.ofReal (8 * s ^ (1 / 4 : ℝ)) * eLpNorm (fun x => F₀ x - F₀' x) 2 volume := by
    have hlim : ∀ᵐ x ∂(volume : Measure Plane),
        Tendsto (fun n : ℕ => (closedBall (0 : Plane) n).indicator h x) atTop (𝓝 (h x)) := by
      refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn
      rw [indicator_of_mem (mem_closedBall_zero_iff.2 hn)]
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (f := fun n => (closedBall (0 : Plane) n).indicator h)
      (fun n => hm.indicator (measurableSet_closedBall : MeasurableSet (closedBall (0 : Plane) n)))
      h hm hlim).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
    rw [eLpNorm_indicator_eq_eLpNorm_restrict
      (measurableSet_closedBall : MeasurableSet (closedBall (0 : Plane) n)).nullMeasurableSet]
    exact eLpNorm_sub_initial_restrict_le hA hA' hcal hcal' hF hF' hF₀ hF₀' ha ha' hs k
      (isCompact_closedBall _ _)
  have e1 : (fun x => A (s, x) (ex k) - A' (s, x) (ex k))
      = (fun x => a k x - a' k x) + h := by
    funext x
    simp only [hh, Pi.add_apply]
    ring
  rw [e1]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add_right hbound _)

/-! ### The result -/

private lemma add_le_sum_fin_two (f : Fin 2 → Fin 2 → ℝ≥0∞) {i j i' j' : Fin 2}
    (h : i ≠ i') : f i j + f i' j' ≤ ∑ a, ∑ b, f a b := by
  have h1 : ∀ a b : Fin 2, f a b ≤ ∑ b, f a b := fun a b =>
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)
  refine (add_le_add (h1 i j) (h1 i' j')).trans ?_
  rw [← Finset.sum_pair (f := fun a => ∑ b, f a b) h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Bounds for `δA(s) = A(s) - A'(s)` in caloric gauge, in terms of the initial data. -/
theorem diff_connection_bounds : ∃ C : ℝ≥0, ∀ (S : ℝ) (A A' : HPlane → HPlane →L[ℝ] ℝ)
    (F₀ F₀' : Plane → ℝ) (a a' : Fin 2 → Plane → ℝ) (g : Fin 2 → Fin 2 → Plane → ℝ), 0 < S →
    IsYMHeatFlow S A → IsYMHeatFlow S A' → IsCaloric S A → IsCaloric S A' →
    HasMagneticData S A F₀ → HasMagneticData S A' F₀' → MemLp F₀ 2 volume → MemLp F₀' 2 volume →
    (∀ k, HasTrace 1 (fun z => A z (ex k)) (a k)) → (∀ k, HasTrace 1 (fun z => A' z (ex k)) (a' k)) →
    (∀ j k, HasWeakDeriv univ (e j) (fun x => a k x - a' k x) (g j k)) →
    eLpNorm (fun x => F₀ x - F₀' x) 2 volume ≤ ∑ j, ∑ k, eLpNorm (g j k) 2 volume ∧
    ∀ s ∈ Ioo 0 S,
      (∀ k, eLpNorm (fun x => A (s, x) (ex k) - A' (s, x) (ex k)) 4 volume ≤
        eLpNorm (fun x => a k x - a' k x) 4 volume +
          C * ENNReal.ofReal (s ^ (1 / 4 : ℝ)) * eLpNorm (fun x => F₀ x - F₀' x) 2 volume) ∧
      eLpNorm (fun x => ∑ l, fderiv ℝ (fun w => A w (ex l) - A' w (ex l)) (s, x) (ex l)) 2 volume ≤
        ∑ j, ∑ k, eLpNorm (g j k) 2 volume := by
  refine ⟨8, fun S A A' F₀ F₀' a a' g hS hA hA' hcal hcal' hF hF' hF₀ hF₀' ha ha' hg => ?_⟩
  have hgm : ∀ j k, AEStronglyMeasurable (g j k) volume := fun j k =>
    (locallyIntegrableOn_univ.1 (hg j k).2.1).aestronglyMeasurable
  refine ⟨?_, fun s hs => ⟨fun k => ?_, ?_⟩⟩
  · rw [eLpNorm_congr_ae (magData_sub_ae hS hA hA' hF hF' hF₀ hF₀' ha ha' hg)]
    exact (eLpNorm_sub_le one_le_two).trans
      (add_le_sum_fin_two (fun j k => eLpNorm (g j k) 2 volume) (by decide))
  · have h8 : ((8 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 8 := by
      rw [ENNReal.ofReal_ofNat]; rfl
    rw [h8, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    exact eLpNorm_four_le hA hA' hcal hcal' hF hF' hF₀ hF₀' ha ha' hg hs k
  · rw [eLpNorm_congr_ae (div_sub_ae hA hA' hcal hcal' ha ha' hg hs)]
    exact (eLpNorm_add_le one_le_two).trans
      (add_le_sum_fin_two (fun j k => eLpNorm (g j k) 2 volume) (by decide))

end Magnetic
