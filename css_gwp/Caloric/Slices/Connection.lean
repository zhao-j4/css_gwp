module

public import css_gwp.Caloric.Defs
import css_gwp.Magnetic.Parabolic.DiffConnection.Basic
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.YangMillsHeatFlow
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Heat.Strichartz
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `L⁴` continuity of the connection of a caloric flow

For a caloric flow, `A_k(s) - A_k(r)` and `A_k(s) - Ā_k` are bounded in `L⁴(ℝ²)` by
`s^{1/4} ‖F̄‖₂`.

## Main statements

* `IsCaloricFlow.eLpNorm_conn_increment_le`: `‖A_k(s) - A_k(r)‖₄ ≤ 8 (s^{1/4} - r^{1/4}) ‖F̄‖₂`.
* `IsCaloricFlow.eLpNorm_conn_sub_data_le`: `‖A_k(s) - Ā_k‖₄ ≤ 8 s^{1/4} ‖F̄‖₂`.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open HelmholtzTransport DiffConnection

private lemma eLpNorm_curv_es_le {T : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {F₀ : Plane → ℝ}
    (hA : IsYMHeatFlow T A) (hF : HasMagneticData T A F₀) (hF₀ : MemLp F₀ 2 volume) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (k : Fin 2) :
    eLpNorm (fun x => curv A es (ex k) (t, x)) 4 volume ≤
      ENNReal.ofReal (2 * t ^ (-(3 / 4) : ℝ)) * eLpNorm F₀ 2 volume := by
  have hheat : (fun x => magField A (t, x)) = heat t F₀ := by
    funext x
    exact magField_eq_heat hA hF hF₀ ht x
  have hsl : ∀ (l : Fin 2) (x : Plane),
      fderiv ℝ (magField A) (t, x) (ex l) = fderiv ℝ (heat t F₀) x (e l) := by
    intro l x
    rw [← hheat, slice_fderiv]
    exact ((contDiffOn_magField (isOpen_slab T) hA.smooth).contDiffAt
      ((isOpen_slab T).mem_nhds (mem_slab_mk ht x))).differentiableAt (by simp)
  have key : ∀ l : Fin 2, eLpNorm (fun x => fderiv ℝ (heat t F₀) x (e l)) 4 volume ≤
      ENNReal.ofReal (2 * t ^ (-(3 / 4) : ℝ)) * eLpNorm F₀ 2 volume := by
    intro l
    refine (Heat.eLpNorm_fderiv_heat_le hF₀.aestronglyMeasurable ht.1 one_le_two
      (by norm_num) l).trans_eq ?_
    congr 4
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv]
    norm_num
  fin_cases k
  · have h : (fun x => curv A es (ex 0) (t, x)) = -fun x => fderiv ℝ (heat t F₀) x (e 1) := by
      funext x
      rw [curv_es_ex_zero hA (mem_slab_mk ht x), Pi.neg_apply, ← hsl]
    change eLpNorm (fun x => curv A es (ex 0) (t, x)) 4 volume ≤ _
    rw [h, eLpNorm_neg]
    exact key 1
  · have h : (fun x => curv A es (ex 1) (t, x)) = fun x => fderiv ℝ (heat t F₀) x (e 0) := by
      funext x
      rw [curv_es_ex_one hA (mem_slab_mk ht x), hsl]
    change eLpNorm (fun x => curv A es (ex 1) (t, x)) 4 volume ≤ _
    rw [h]
    exact key 0

private lemma lintegral_rpow_neg_three_quarters {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ∫⁻ t in Ioc r s, ENNReal.ofReal (2 * t ^ (-(3 / 4) : ℝ))
      = ENNReal.ofReal (8 * (s ^ (1 / 4 : ℝ) - r ^ (1 / 4 : ℝ))) := by
  have hint : IntegrableOn (fun t : ℝ => 2 * t ^ (-(3 / 4) : ℝ)) (Ioc r s) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := r) (b := s)
      (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul 2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).1 h
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      mul_nonneg zero_le_two (Real.rpow_nonneg (hr.trans ht.1.le) _)),
    ← intervalIntegral.integral_of_le hrs, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  refine congrArg _ ?_
  rw [show (-(3 / 4) : ℝ) + 1 = 1 / 4 by norm_num]
  ring

/-- Fatou on an exhaustion by balls: a uniform bound of the `L^p` norms on all closed balls is a
bound of the `L^p` norm on the plane. -/
theorem eLpNorm_le_of_forall_closedBall {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    {p M : ℝ≥0∞} (hf : AEStronglyMeasurable f volume)
    (h : ∀ n : ℕ, eLpNorm f p (volume.restrict (closedBall (0 : Plane) n)) ≤ M) :
    eLpNorm f p volume ≤ M := by
  have hlim : ∀ᵐ x ∂(volume : Measure Plane),
      Tendsto (fun n : ℕ => (closedBall (0 : Plane) n).indicator f x) atTop (𝓝 (f x)) := by
    refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn
    rw [indicator_of_mem (mem_closedBall_zero_iff.2 hn)]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (f := fun n : ℕ => (closedBall (0 : Plane) n).indicator f)
    (fun n => hf.indicator (measurableSet_closedBall : MeasurableSet (closedBall (0 : Plane) n)))
    f hf hlim).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_closedBall : MeasurableSet (closedBall (0 : Plane) n)).nullMeasurableSet]
  exact h n

private lemma eLpNorm_increment_restrict_le {T : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    {F₀ : Plane → ℝ} (hA : IsYMHeatFlow T A) (hcal : IsCaloric T A)
    (hF : HasMagneticData T A F₀) (hF₀ : MemLp F₀ 2 volume) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hsT : s < T) (k : Fin 2) {K : Set Plane} (hK : IsCompact K) :
    eLpNorm (fun x => A (s, x) (ex k) - A (r, x) (ex k)) 4 (volume.restrict K) ≤
      ENNReal.ofReal (8 * (s ^ (1 / 4 : ℝ) - r ^ (1 / 4 : ℝ))) * eLpNorm F₀ 2 volume := by
  have : IsFiniteMeasure (volume.restrict K : Measure Plane) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hs : s ∈ Ioo 0 T := ⟨hr.trans_le hrs, hsT⟩
  have hrm : r ∈ Ioo 0 T := ⟨hr, hrs.trans_lt hsT⟩
  have hsub : Ioc r s ⊆ Ioo 0 T := fun t ht => ⟨hr.trans ht.1, ht.2.trans_lt hsT⟩
  set W : ℝ → Plane → ℝ := fun t x => curv A es (ex k) (t, x) with hW
  have hWc : ContinuousOn (Function.uncurry W) (slab T) := continuousOn_curv_es hA k
  have hcont : Continuous (fun x => A (s, x) (ex k) - A (r, x) (ex k)) :=
    (continuous_slice_A hA hs _).sub (continuous_slice_A hA hrm _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have h := Heat.eLpNorm_le_lintegral_eLpNorm (μ := volume.restrict K)
    (ν := volume.restrict (Ioc r s))
    (f := fun x => A (s, x) (ex k) - A (r, x) (ex k))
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
      have e1 : A (s, x) (ex k) - A (r, x) (ex k) = ∫ t in Ioc r s, W t x := by
        rw [← intervalIntegral.integral_of_le hrs, hW, integral_curv_es hA hcal hs hrm]
      rw [e1]
      exact eNorm_integral_le_lintegral_eNorm _)
  refine h.trans ?_
  refine (lintegral_mono_ae (g := fun t => ENNReal.ofReal (2 * t ^ (-(3 / 4) : ℝ))
    * eLpNorm F₀ 2 volume) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)).trans ?_
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_curv_es_le hA hF hF₀ (hsub ht) k)
  · rw [lintegral_mul_const' _ _ hF₀.eLpNorm_ne_top,
      lintegral_rpow_neg_three_quarters hr.le hrs]

/-- **Continuity of the connection in `L⁴`**: in caloric gauge
`‖A_k(s) - A_k(r)‖_{L⁴} ≤ 8 (s^{1/4} - r^{1/4}) ‖F̄‖_{L²}` for `0 < r ≤ s < T`. -/
theorem IsCaloricFlow.eLpNorm_conn_increment_le {T : ℝ} {X : FEConfig}
    {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ} (h : IsCaloricFlow T X A φ) {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hsT : s < T) (k : Fin 2) :
    eLpNorm (fun x : Plane => A (s, x) (ex k) - A (r, x) (ex k)) 4 volume ≤
      ENNReal.ofReal (8 * (s ^ (1 / 4 : ℝ) - r ^ (1 / 4 : ℝ))) * eLpNorm X.F 2 volume := by
  have hF₀ : MemLp X.F 2 volume :=
    (X.memLp_da 0 1).sub (X.memLp_da 1 0)
  refine eLpNorm_le_of_forall_closedBall ?_ fun n =>
    eLpNorm_increment_restrict_le h.ym h.caloric h.mag hF₀ hr hrs hsT k (isCompact_closedBall _ _)
  exact ((continuous_slice_A h.ym ⟨hr.trans_le hrs, hsT⟩ _).sub
    (continuous_slice_A h.ym ⟨hr, hrs.trans_lt hsT⟩ _)).aestronglyMeasurable

/-- **The connection attains its data in `L⁴`**: in caloric gauge
`‖A_k(s) - Ā_k‖_{L⁴} ≤ 8 s^{1/4} ‖F̄‖_{L²}` for `0 < s < T`. -/
theorem IsCaloricFlow.eLpNorm_conn_sub_data_le {T : ℝ} {X : FEConfig}
    {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ} (h : IsCaloricFlow T X A φ) {s : ℝ}
    (hs : s ∈ Ioo 0 T) (k : Fin 2) :
    eLpNorm (fun x : Plane => A (s, x) (ex k) - X.a k x) 4 volume ≤
      ENNReal.ofReal (8 * s ^ (1 / 4 : ℝ)) * eLpNorm X.F 2 volume := by
  have hT : 0 < T := hs.1.trans hs.2
  have hF₀ : MemLp X.F 2 volume := (X.memLp_da 0 1).sub (X.memLp_da 1 0)
  have hds : Continuous fun x => A (s, x) (ex k) := continuous_slice_A h.ym hs _
  have ha : AEStronglyMeasurable (X.a k) volume := (X.memLp_a k).aestronglyMeasurable
  refine eLpNorm_le_of_forall_closedBall (hds.aestronglyMeasurable.sub ha) fun n => ?_
  set K := closedBall (0 : Plane) n with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  set r : ℕ → ℝ := fun n => s / (n + 2) with hr
  have hr0 : ∀ n, 0 < r n := fun n => div_pos hs.1 (by positivity)
  have hrs : ∀ n, r n ≤ s := fun n =>
    div_le_self hs.1.le (by have := n.cast_nonneg (α := ℝ); linarith)
  have hrT : ∀ n, r n ∈ Ioo 0 T := fun n => ⟨hr0 n, (hrs n).trans_lt hs.2⟩
  have hrlim : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hr0⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hmeas : TendstoInMeasure (volume.restrict K) (fun n x => A (r n, x) (ex k)) atTop
      (X.a k) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ((h.trace_a k K hK).comp hrlim)
  obtain ⟨ns, -, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hlim : ∀ᵐ x ∂(volume.restrict K),
      Tendsto (fun n => A (s, x) (ex k) - A (r (ns n), x) (ex k)) atTop
        (𝓝 (A (s, x) (ex k) - X.a k x)) :=
    hae.mono fun x hx => tendsto_const_nhds.sub hx
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (f := fun n x => A (s, x) (ex k) - A (r (ns n), x) (ex k))
    (fun n => (hds.sub (continuous_slice_A h.ym (hrT (ns n)) _)).aestronglyMeasurable) _
    (hds.aestronglyMeasurable.sub ha.restrict) hlim).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
  refine (eLpNorm_increment_restrict_le h.ym h.caloric h.mag hF₀ (hr0 _) (hrs _) hs.2 k hK).trans
    ?_
  gcongr
  exact sub_le_self _ (Real.rpow_nonneg (hr0 _).le _)

end Magnetic
