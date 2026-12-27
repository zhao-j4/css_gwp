module

public import css_gwp.Conclusion.Distributional.HeatGauge.Defs
import css_gwp.Conclusion.Distributional.HeatGauge.Jet
import css_gwp.Conclusion.Distributional.HeatGauge.Stationary
import css_gwp.Magnetic.Analysis.SobolevH1
import css_gwp.Magnetic.Analysis.WeakPartial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The heat equation for the gauge function: existence

`χ(t) = ∫₀^t e^{(t-r)Δ} (f + k(r)) dr` solves `∂_tχ - Δχ = f + k` in `L²` with `χ(0) = 0`,
and `χ ∈ C([0, T]; H²)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Magnetic.HeatGaugeAux

/-! ### The part of the source which depends on time -/

private noncomputable def Kl (κ : ℝ → L2) (t : ℝ) : W := ∫ τ in Ioc 0 t, jet τ (κ (t - τ))

private structure Source (T : ℝ) (κ : ℝ → L2) (g : ℝ → ℝ) : Prop where
  cont : ContinuousOn κ (Icc 0 T)
  int : IntegrableOn g (Ioc 0 T)
  bound : ∀ τ ∈ Ioc 0 T, ∀ s ∈ Icc 0 T, ‖jet τ (κ s)‖ ≤ g τ

namespace Source

variable {T : ℝ} {κ : ℝ → L2} {g : ℝ → ℝ}

private lemma aesm (h : Source T κ g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun τ => jet τ (κ (t - τ))) (volume.restrict (Ioo 0 t)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
  refine ContinuousOn.comp (g := fun p : ℝ × L2 => jet p.1 p.2)
    (f := fun τ => (τ, κ (t - τ))) continuousOn_jet ?_ fun τ hτ => ⟨hτ.1, mem_univ _⟩
  refine continuousOn_id.prodMk (h.cont.comp (continuous_const.sub continuous_id).continuousOn
    fun τ hτ => ?_)
  exact ⟨sub_nonneg.2 hτ.2.le, (sub_le_self _ hτ.1.le).trans ht.2⟩

private lemma integrableOn (h : Source T κ g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun τ => jet τ (κ (t - τ))) (Ioc 0 t) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (h.int.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))).mono'
    (h.aesm ht) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  exact h.bound τ ⟨hτ.1, hτ.2.le.trans ht.2⟩ _
    ⟨sub_nonneg.2 hτ.2.le, (sub_le_self _ hτ.1.le).trans ht.2⟩

private lemma Kl_eq (κ : ℝ → L2) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    Kl κ t = ∫ τ in Ioc 0 T, (Iio t).indicator (fun τ => jet τ (κ (t - τ))) τ := by
  rw [setIntegral_indicator measurableSet_Iio, Kl, integral_Ioc_eq_integral_Ioo]
  congr 2
  ext τ
  simp only [mem_Ioo, mem_inter_iff, mem_Ioc, mem_Iio]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2.le.trans ht.2⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩

private lemma continuousOn_Kl (h : Source T κ g) : ContinuousOn (Kl κ) (Icc 0 T) := by
  intro t ht
  have key : Tendsto (fun r => ∫ τ in Ioc 0 T,
      (Iio r).indicator (fun τ => jet τ (κ (r - τ))) τ) (𝓝[Icc 0 T] t)
      (𝓝 (∫ τ in Ioc 0 T, (Iio t).indicator (fun τ => jet τ (κ (t - τ))) τ)) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ h.int ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 ?_
      rw [Measure.restrict_restrict measurableSet_Iio]
      refine (h.aesm hr).mono_set fun τ hτ => ?_
      exact ⟨hτ.2.1, hτ.1⟩
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      by_cases hτr : τ < r
      · rw [indicator_of_mem (mem_Iio.2 hτr)]
        exact h.bound τ hτ _ ⟨sub_nonneg.2 hτr.le, (sub_le_self _ hτ.1.le).trans hr.2⟩
      · rw [indicator_of_notMem (by simpa using hτr), norm_zero]
        exact (norm_nonneg _).trans (h.bound τ hτ 0 ⟨le_rfl, ht.1.trans ht.2⟩)
    · have hne : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), τ ≠ t :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton t))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with τ hτ hτt
      rcases lt_or_gt_of_ne hτt with hlt | hgt
      · rw [indicator_of_mem (mem_Iio.2 hlt)]
        have hev : ∀ᶠ r in 𝓝[Icc 0 T] t, τ < r :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)
        have hsub : Tendsto (fun r => r - τ) (𝓝[{r | τ < r} ∩ Icc 0 T] t)
            (𝓝[Icc 0 T] (t - τ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact ((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with r hr
            have h1 : τ < r := hr.1
            exact ⟨sub_nonneg.2 h1.le, (sub_le_self _ hτ.1.le).trans hr.2.2⟩
        have hmem : t - τ ∈ Icc 0 T :=
          ⟨sub_nonneg.2 hlt.le, (sub_le_self _ hτ.1.le).trans ht.2⟩
        have hle : 𝓝[Icc 0 T] t ≤ 𝓝[{r | τ < r} ∩ Icc 0 T] t :=
          le_inf nhdsWithin_le_nhds (le_principal_iff.2 (inter_mem hev self_mem_nhdsWithin))
        have h1 := ((jet τ).continuous.tendsto _).comp
          ((h.cont _ hmem).tendsto.comp (hsub.mono_left hle))
        refine h1.congr' ?_
        filter_upwards [hev] with r hr
        rw [indicator_of_mem (mem_Iio.2 hr)]
        rfl
      · rw [indicator_of_notMem (by simpa using hgt.le)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hgt)] with r hr
        rw [indicator_of_notMem]
        exact not_lt.2 (le_of_lt hr)
  change Tendsto (Kl κ) (𝓝[Icc 0 T] t) (𝓝 (Kl κ t))
  rw [Kl_eq κ ht]
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (Kl_eq κ hr).symm

private lemma compat_Kl (κ : ℝ → L2) (t : ℝ) : Compat (Kl κ t) := by
  refine compat_integral ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  exact compat_jet hτ.1 _

private lemma Kl_apply (h : Source T κ g) {t : ℝ} (ht : t ∈ Icc 0 T) (L : W →L[ℝ] L2) :
    L (Kl κ t) = ∫ σ in (0 : ℝ)..t, L (jet (t - σ) (κ σ)) := by
  have h1 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun τ => L (jet τ (κ (t - τ)))) t
  rw [sub_self, sub_zero] at h1
  simp only [sub_sub_cancel] at h1
  rw [h1, intervalIntegral.integral_of_le ht.1, Kl, L.integral_comp_comm (h.integrableOn ht)]

/-- `∫₀^t Δ K(r) dr = ∫₀^t (e^{(t-σ)Δ} κ(σ) - κ(σ)) dσ`. -/
private lemma integral_lapJet_Kl (h : Source T κ g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ r in (0 : ℝ)..t, lapJet (Kl κ r) =
      ∫ σ in (0 : ℝ)..t, (P (t - σ) (κ σ) - κ σ) := by
  set G : ℝ → ℝ := (Ioc 0 T).indicator fun τ => ‖lapJet‖ * g τ with hG
  have hGi : Integrable G :=
    (integrable_indicator_iff measurableSet_Ioc).2 (h.int.const_mul _)
  have hG0 : ∀ τ, 0 ≤ G τ := by
    intro τ
    refine indicator_nonneg (fun τ hτ => mul_nonneg (norm_nonneg _) ?_) τ
    exact (norm_nonneg _).trans (h.bound τ hτ 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  have hlap : ∀ τ ∈ Ioc 0 T, ∀ s ∈ Icc 0 T, ‖lapOp τ (κ s)‖ ≤ G τ := by
    intro τ hτ s hs
    rw [← lapJet_jet, hG, indicator_of_mem hτ]
    exact (lapJet.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h.bound τ hτ s hs) (norm_nonneg _))
  set I : Set ℝ := Ioc 0 t with hI
  have hIsub : ∀ r ∈ I, r ∈ Icc 0 T := fun r hr => ⟨hr.1.le, hr.2.trans ht.2⟩
  set A : Set (ℝ × ℝ) := {p | p.2 < p.1} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  set H : ℝ × ℝ → L2 := A.indicator fun p => lapOp (p.1 - p.2) (κ p.2) with hH
  have hHm : AEStronglyMeasurable H ((volume.restrict I).prod (volume.restrict I)) := by
    refine (aestronglyMeasurable_indicator_iff hAm).2 ?_
    rw [Measure.prod_restrict, Measure.restrict_restrict hAm]
    refine ContinuousOn.aestronglyMeasurable ?_
      (hAm.inter (measurableSet_Ioc.prod measurableSet_Ioc))
    refine ContinuousOn.comp (g := fun q : ℝ × L2 => lapOp q.1 q.2)
      (f := fun p : ℝ × ℝ => (p.1 - p.2, κ p.2)) continuousOn_lapOp ?_
      fun p hp => ⟨sub_pos.2 hp.1, mem_univ _⟩
    refine (continuous_fst.sub continuous_snd).continuousOn.prodMk
      (h.cont.comp continuous_snd.continuousOn fun p hp => hIsub _ hp.2.2)
  have hHb : ∀ σ ∈ I, ∀ r ∈ I, ‖H (r, σ)‖ ≤ G (r - σ) := by
    intro σ hσ r hr
    by_cases hlt : σ < r
    · rw [hH, indicator_of_mem (show (r, σ) ∈ A from hlt)]
      exact hlap _ ⟨sub_pos.2 hlt, (sub_le_self _ hσ.1.le).trans (hr.2.trans ht.2)⟩ _ (hIsub _ hσ)
    · rw [hH, indicator_of_notMem (show (r, σ) ∉ A from hlt), norm_zero]
      exact hG0 _
  have hsec : ∀ σ ∈ I, IntegrableOn (fun r => H (r, σ)) I → ∫ r in I, ‖H (r, σ)‖ ≤ ∫ τ, G τ := by
    intro σ hσ hi
    rw [← integral_sub_right_eq_self G σ]
    refine (integral_mono_ae hi.norm (hGi.comp_sub_right σ).integrableOn ?_).trans
      (setIntegral_le_integral (hGi.comp_sub_right σ)
        (Eventually.of_forall fun r => hG0 _))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hHb σ hσ r hr
  have hint : Integrable H ((volume.restrict I).prod (volume.restrict I)) := by
    have h1 : ∀ᵐ σ ∂volume.restrict I, IntegrableOn (fun r => H (r, σ)) I := by
      filter_upwards [hHm.prod_swap.prodMk_left, ae_restrict_mem measurableSet_Ioc] with σ hm hσ
      refine (hGi.comp_sub_right σ).integrableOn.mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hHb σ hσ r hr
    refine (integrable_prod_iff' hHm).2 ⟨h1, ?_⟩
    refine Integrable.mono' (g := fun _ => ∫ τ, G τ) (integrableOn_const (by simp [hI]))
      hHm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with σ hi hσ
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hsec σ hσ hi
  have hL : ∀ r ∈ I, lapJet (Kl κ r) = ∫ σ in I, H (r, σ) := by
    intro r hr
    rw [h.Kl_apply (hIsub r hr) lapJet]
    simp only [lapJet_jet]
    rw [intervalIntegral.integral_of_le hr.1.le,
      integral_Ioc_eq_integral_Ioo]
    have h2 : (fun σ => H (r, σ)) = (Iio r).indicator fun σ => lapOp (r - σ) (κ σ) := by
      funext σ
      simp only [hH, indicator_apply, hA, mem_ofPred_eq, mem_Iio]
    rw [h2, setIntegral_indicator measurableSet_Iio]
    congr 2
    ext σ
    simp only [mem_Ioo, mem_inter_iff, hI, mem_Ioc, mem_Iio]
    constructor
    · rintro ⟨a1, a2⟩
      exact ⟨⟨a1, a2.le.trans hr.2⟩, a2⟩
    · rintro ⟨⟨a1, _⟩, a2⟩
      exact ⟨a1, a2⟩
  have hR : ∀ σ ∈ I, ∫ r in I, H (r, σ) = P (t - σ) (κ σ) - κ σ := by
    intro σ hσ
    have h2 : (fun r => H (r, σ)) = (Ioi σ).indicator fun r => lapOp (r - σ) (κ σ) := by
      funext r
      simp only [hH, indicator_apply, hA, mem_ofPred_eq, mem_Ioi]
    have h3 : I ∩ Ioi σ = Ioc σ t := by
      ext r
      simp only [hI, mem_inter_iff, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨⟨_, a2⟩, a3⟩
        exact ⟨a3, a2⟩
      · rintro ⟨a1, a2⟩
        exact ⟨⟨hσ.1.trans a1, a2⟩, a1⟩
    have h4 := intervalIntegral.integral_comp_sub_right (a := σ) (b := t)
      (fun τ => lapOp τ (κ σ)) σ
    rw [sub_self] at h4
    rw [h2, setIntegral_indicator measurableSet_Ioi, h3,
      ← intervalIntegral.integral_of_le hσ.2, h4]
    refine integral_lap_zero (sub_nonneg.2 hσ.2) _ ?_
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.2 hσ.2)]
    have hsub : Ioo 0 (t - σ) ⊆ Ioc 0 T := fun τ hτ =>
      ⟨hτ.1, hτ.2.le.trans ((sub_le_self _ hσ.1.le).trans ht.2)⟩
    refine hGi.integrableOn.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) ?_
    · exact ContinuousOn.comp (g := fun q : ℝ × L2 => lapOp q.1 q.2) (f := fun τ => (τ, κ σ))
        continuousOn_lapOp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ => ⟨hτ.1, mem_univ _⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      exact hlap τ (hsub hτ) _ (hIsub σ hσ)
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    setIntegral_congr_fun measurableSet_Ioc hL,
    ← setIntegral_congr_fun measurableSet_Ioc hR]
  exact integral_integral_swap (f := fun r σ => H (r, σ)) hint

end Source

/-! ### Existence -/

private lemma memLp_four_of_weak {u : Plane → ℝ} {g : Fin 2 → Plane → ℝ} (hu : MemLp u 2 volume)
    (hg : ∀ j, MemLp (g j) 2 volume) (hw : ∀ j, HasWeakDeriv univ (e j) u (g j)) :
    MemLp u 4 volume := by
  obtain ⟨C, hC⟩ := ladyzhenskaya_H1
  have hu' : MemLp (fun x => (u x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hu
  have hg' : ∀ j, MemLp (fun x => (g j x : ℂ)) 2 volume :=
    fun j => Complex.ofRealCLM.comp_memLp' (hg j)
  have h := hC (fun x => (u x : ℂ)) (fun j x => (g j x : ℂ)) hu' hg'
    (fun j => hasWeakPartial_iff.2 ((hw j).clm_comp Complex.ofRealCLM))
  have h4 : eLpNorm (fun x => (u x : ℂ)) 4 volume = eLpNorm u 4 volume :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hu.aestronglyMeasurable) hu.aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_real _)
  rw [h4] at h
  have hfin : (C : ℝ≥0∞) * eLpNorm (fun x => (u x : ℂ)) 2 volume *
      eLpNorm (fun x => ‖(g 0 x : ℂ)‖ + ‖(g 1 x : ℂ)‖) 2 volume < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hu'.eLpNorm_lt_top)
      ((hg' 0).norm.add (hg' 1).norm).eLpNorm_lt_top
  have h2 : eLpNorm u 4 volume < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have := h.trans_lt hfin
    rw [htop, ENNReal.top_pow two_ne_zero] at this
    exact lt_irrefl _ this
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 h2

/-- The gauge function of a compatible jet. -/
private noncomputable def gaugeOf (w : W) (hw : Compat w) : Gauge where
  χ := w i0
  dχ k := w (i1 k)
  ddχ j k := w (i2 j k)
  weak_d := hw.1
  weak_dd := hw.2
  memLp_d k := memLp_four_of_weak (Lp.memLp _) (fun _ => Lp.memLp _) fun j => hw.2 j k
  memLp_dd _ _ := Lp.memLp _

private lemma eLpNorm_coe_sub (a b : L2) :
    eLpNorm (fun x => a x - b x) 2 volume = edist a b :=
  (Lp.edist_def a b).symm

public theorem exists_isHeatGauge {T θ : ℝ} (hT : 0 < T) (hθ : θ < 1) {f : Plane → ℝ}
    (hf : MemLp f 2 volume) {k : ℝ → Plane → ℝ} (hk : ∀ t ∈ Icc 0 T, MemLp (k t) 2 volume)
    (hkc : ∀ t ∈ Icc 0 T, Tendsto (fun r => eLpNorm (fun x => k r x - k t x) 2 volume)
      (𝓝[Icc 0 T] t) (𝓝 0))
    {C : ℝ≥0} (h1 : ∀ t ∈ Icc 0 T, ∀ τ ∈ Ioc 0 T,
      gradNorm 2 2 (heat τ (k t)) ≤ C * ENNReal.ofReal (τ ^ (-θ))) :
    ∃ g : ℝ → Gauge, IsHeatGauge T (fun t x => f x + k t x) g := by
  classical
  set v : L2 := hf.toLp f with hv
  set q : ℝ → L2 := fun s => if h : MemLp (k s) 2 volume then h.toLp _ else 0 with hq
  have hqk : ∀ s ∈ Icc 0 T, q s =ᵐ[volume] k s := by
    intro s hs
    simp only [hq, dite_eq_left (hk s hs)]
    exact (hk s hs).coeFn_toLp
  have hqc : ContinuousOn q (Icc 0 T) := by
    intro t ht
    change Tendsto q (𝓝[Icc 0 T] t) (𝓝 (q t))
    rw [tendsto_iff_edist_tendsto_0]
    refine (hkc t ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← eLpNorm_coe_sub]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hqk r hr, hqk t ht] with x a b
    rw [a, b]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hqc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT.le⟩)
  obtain ⟨C1, hC1⟩ := op_norm_le 1
  set G : ℝ → ℝ := fun τ => M + C1 * τ ^ (-(1 / 2 : ℝ)) * M + C * τ ^ (-θ) with hG
  have hGi : IntegrableOn G (Ioc 0 T) := by
    have hr : ∀ a : ℝ, -1 < a → IntegrableOn (fun τ : ℝ => τ ^ a) (Ioc 0 T) := fun a ha =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
        (intervalIntegral.intervalIntegrable_rpow' ha)
    refine Integrable.add (Integrable.add (integrableOn_const (by simp)) ?_) ?_
    · exact ((hr _ (by norm_num)).const_mul _).mul_const _
    · exact (hr _ (by linarith)).const_mul _
  have hsrc : Source T q G := by
    refine ⟨hqc, hGi, fun τ hτ s hs => ?_⟩
    have hτ0 : 0 < τ := hτ.1
    have a1 : (0 : ℝ) ≤ C1 * τ ^ (-(1 / 2 : ℝ)) * M :=
      mul_nonneg (mul_nonneg C1.2 (Real.rpow_nonneg hτ0.le _)) hM0
    have a2 : (0 : ℝ) ≤ C * τ ^ (-θ) := mul_nonneg C.2 (Real.rpow_nonneg hτ0.le _)
    have hG0 : 0 ≤ G τ := by simp only [hG]; linarith
    refine (pi_norm_le_iff_of_nonneg hG0).2 fun i => ?_
    rcases i with _ | j | ⟨j, l⟩
    · change ‖op [] τ (q s)‖ ≤ G τ
      refine (op_nil_norm_le _ _).trans ((hM s hs).trans ?_)
      simp only [hG]
      linarith
    · change ‖op [j] τ (q s)‖ ≤ G τ
      have := hC1 [j] rfl τ hτ0 (q s)
      rw [Nat.cast_one] at this
      have h3 : (C1 : ℝ) * τ ^ (-(1 / 2 : ℝ)) * ‖q s‖ ≤ C1 * τ ^ (-(1 / 2 : ℝ)) * M :=
        mul_le_mul_of_nonneg_left (hM s hs) (mul_nonneg C1.2 (Real.rpow_nonneg hτ0.le _))
      simp only [hG]
      linarith
    · change ‖op [j, l] τ (q s)‖ ≤ G τ
      have h3 : eLpNorm (op [j, l] τ (q s)) 2 volume ≤ C * ENNReal.ofReal (τ ^ (-θ)) := by
        have e1 : (op [j, l] τ (q s) : Plane → ℝ) =ᵐ[volume] iterD e [j, l] (heat τ (k s)) := by
          rw [← iterD_heat_congr [j, l] (Lp.memLp _) (hqk s hs) hτ0]
          exact op_ae _ hτ0 _
        rw [eLpNorm_congr_ae e1]
        refine le_trans ?_ (h1 s hs τ hτ)
        unfold gradNorm
        have e2 : List.ofFn ![j, l] = [j, l] := by simp
        rw [← e2]
        exact Finset.single_le_sum (f := fun J : Fin 2 → Fin 2 =>
          eLpNorm (iterD e (List.ofFn J) (heat τ (k s))) 2 volume)
          (a := ![j, l]) (fun _ _ => zero_le)
          (Finset.mem_univ ![j, l])
      have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
        ENNReal.ofReal_ne_top) h3
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hτ0.le _), ← Lp.norm_def] at h4
      simp only [hG]
      linarith
  set X : ℝ → W := fun t => if t ∈ Icc 0 T then Fl v t + Kl q t else 0 with hX
  have hXI : ∀ t ∈ Icc 0 T, X t = Fl v t + Kl q t := fun t ht => ite_eq_left ht
  have hXc : ContinuousOn X (Icc 0 T) :=
    ((continuous_Fl v).continuousOn.add hsrc.continuousOn_Kl).congr hXI
  have hXw : ∀ t, Compat (X t) := by
    intro t
    simp only [hX]
    split_ifs
    · exact compat_add (compat_Fl v t) (Source.compat_Kl q t)
    · exact compat_zero
  set D : ℝ → L2 := fun r => lapJet (X r) + v + q r with hD
  have hDc : ContinuousOn D (Icc 0 T) :=
    ((lapJet.continuous.comp_continuousOn hXc).add continuousOn_const).add hqc
  have hXD : ∀ t ∈ Icc 0 T, X t i0 = ∫ r in (0 : ℝ)..t, D r := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have i1' : IntervalIntegrable (fun r => P r v) volume 0 t :=
      (continuous_P_left v).intervalIntegrable _ _
    have i2' : IntervalIntegrable (fun r => lapJet (Kl q r)) volume 0 t :=
      ((lapJet.continuous.comp_continuousOn hsrc.continuousOn_Kl).mono hsub).intervalIntegrable
    have i3' : IntervalIntegrable q volume 0 t := (hqc.mono hsub).intervalIntegrable
    have i4' : IntervalIntegrable (fun σ => P (t - σ) (q σ)) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.comp (g := fun p : ℝ × L2 => P p.1 p.2)
        (f := fun σ => (t - σ, q σ)) continuous_P.continuousOn ?_ (mapsTo_univ _ _)
      exact (continuous_const.sub continuous_id).continuousOn.prodMk (hqc.mono hsub)
    have e1 : ∫ r in (0 : ℝ)..t, D r = ∫ r in (0 : ℝ)..t, (P r v + lapJet (Kl q r) + q r) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr' := hsub hr
      simp only [hD]
      rw [hXI r hr', map_add, lapJet_Fl v hr'.1]
      abel
    have e2 : Kl q t i0 = ∫ σ in (0 : ℝ)..t, P (t - σ) (q σ) := by
      refine (hsrc.Kl_apply ht (ContinuousLinearMap.proj (R := ℝ) i0)).trans ?_
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
      exact (P_of_pos (sub_pos.2 hσ.2) _).symm
    rw [e1, intervalIntegral.integral_add (i1'.add i2') i3',
      intervalIntegral.integral_add i1' i2', hsrc.integral_lapJet_Kl ht,
      intervalIntegral.integral_sub i4' i3', hXI t ht, Pi.add_apply, Fl_i0 v ht.1, e2]
    abel
  refine ⟨fun t => gaugeOf (X t) (hXw t), ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : X 0 = 0 := by
      rw [hXI 0 ⟨le_rfl, hT.le⟩, Fl_zero, zero_add, Kl, Ioc_self, setIntegral_empty]
    change (X 0 i0 : Plane → ℝ) =ᵐ[volume] 0
    rw [h0]
    exact Lp.coeFn_zero ℝ 2 volume
  · intro t _
    exact Lp.memLp (X t i0)
  · intro t _ j
    exact Lp.memLp (X t (i1 j))
  · intro t ht
    have hc : ∀ i, Tendsto (fun r => edist (X r i) (X t i)) (𝓝[Icc 0 T] t) (𝓝 0) := fun i =>
      tendsto_iff_edist_tendsto_0.1 (((continuous_apply i).tendsto _).comp (hXc t ht))
    have h := ((hc i0).add (tendsto_finsetSum Finset.univ fun j _ => hc (i1 j))).add
      (tendsto_finsetSum Finset.univ fun j _ =>
        tendsto_finsetSum Finset.univ fun l _ => hc (i2 j l))
    simp only [Finset.sum_const_zero, add_zero] at h
    refine h.congr fun r => ?_
    simp only [Gauge.hTwoDiff, gaugeOf, eLpNorm_coe_sub]
  · intro t ht
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hderiv : HasDerivAt (fun r => X r i0) (D t) t := by
      have hmem : Ioo 0 T ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
      have h := intervalIntegral.integral_hasDerivAt_right (f := D) (a := 0) (b := t)
        ((hDc.mono (by
          rw [uIcc_of_le htI.1]
          exact Icc_subset_Icc_right htI.2)).intervalIntegrable)
        ((hDc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hDc.continuousAt (Icc_mem_nhds ht.1 ht.2))
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hmem] with r hr
      exact hXD r (Ioo_subset_Icc_self hr)
    have h := tendsto_iff_edist_tendsto_0.1 (hasDerivAt_iff_tendsto_slope.1 hderiv)
    refine h.congr fun r => ?_
    rw [← eLpNorm_coe_sub]
    refine eLpNorm_congr_ae ?_
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (r - t)⁻¹ (X r i0 - X t i0), Lp.coeFn_sub (X r i0) (X t i0),
      Lp.coeFn_add (lapJet (X t) + v) (q t), Lp.coeFn_add (lapJet (X t)) v,
      Lp.coeFn_add (X t (i2 0 0)) (X t (i2 1 1)), hf.coeFn_toLp, hqk t htI]
      with x a1 a2 a3 a4 a5 a6 a7
    simp only [hD, gaugeOf, Fin.sum_univ_two]
    have a6' : v x = f x := a6
    rw [a1, Pi.smul_apply, a2, a3, Pi.add_apply, a4, Pi.add_apply, lapJet_apply, a5]
    simp only [Pi.sub_apply, Pi.add_apply, smul_eq_mul, a6', a7]
    ring

end Magnetic
