module

public import css_gwp.Caloric.GradientSmoothing
public import css_gwp.Magnetic.Parabolic.Norms
public import css_gwp.Magnetic.Covariant.Iterated
public import css_gwp.Magnetic.Heat.Strichartz

/-!
# The scalar field minus its initial datum

`‖φ(s) - φ̄‖_{L²} ≲ s^{1/2} ‖𝐃φ̄‖_{L²}` for a caloric solution of the covariant heat equation, and
the passage from bounds on closed balls to bounds on the plane.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

/-- A bound for the `L²` norms on all closed balls bounds the `L²` norm on the plane. -/
theorem eLpNorm_two_le_of_forall_closedBall {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    {B : ℝ≥0∞}
    (h : ∀ n : ℕ, eLpNorm f 2 (volume.restrict (Metric.closedBall 0 n)) ≤ B) :
    eLpNorm f 2 volume ≤ B := by
  have key : ∀ μ : Measure Plane, AEStronglyMeasurable f μ →
      eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := fun μ hμ => eLpNorm_two_sq hμ
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  have hU : ⋃ n : ℕ, Metric.closedBall (0 : Plane) n = univ := Metric.iUnion_closedBall_nat 0
  have hmono : Monotone fun n : ℕ => Metric.closedBall (0 : Plane) n := fun a b hab =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast hab)
  rw [key _ hf, ← setLIntegral_univ, ← hU,
    setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun n => ?_
  rw [← key _ hf.restrict]
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).2 (h n)

/-- A continuous function on the plane is in every `L^p` over a compact set. -/
theorem memLp_restrict_of_continuous {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : Continuous f) {K : Set Plane} (hK : IsCompact K) {p : ℝ≥0∞} :
    MemLp f p (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    (ae_restrict_of_forall_mem hK.measurableSet hM)

/-- `∫_0^s t^{-1/2} dt = 2 s^{1/2}`. -/
theorem lintegral_rpow_neg_half {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ t in Ioo 0 s, ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) =
      ENNReal.ofReal (2 * s ^ (1 / 2 : ℝ)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (Ioc 0 s) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) (r := -(1 / 2))
      (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).1 this
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hs, integral_rpow (Or.inl (by norm_num))]
  have h1 : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h1, Real.zero_rpow (by norm_num)]
  congr 1
  ring

/-- `‖φ(s) - φ̄‖_{L²} ≤ C s^{1/2} ‖𝐃φ̄‖_{L²}`. -/
theorem IsCaloricFlow.eLpNorm_sub_data_le : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ s ∈ Ioo 0 S,
    eLpNorm (fun x : Plane => φ (s, x) - X.φ x) 2 volume ≤
      C * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ∑ j, eLpNorm (X.Dφ j) 2 volume := by
  obtain ⟨C, hC⟩ := covD_smoothing 1
  refine ⟨2 * C, fun S X A φ hS h hF s hs => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hcov : ∀ j : Fin 2, ContDiffOn ℝ ∞ (covD A (ex j) (covD A (ex j) φ)) (slab S) :=
    fun j => contDiffOn_covD (isOpen_slab S) h.ym.smooth
      (contDiffOn_covD (isOpen_slab S) h.ym.smooth h.smooth (ex j)) (ex j)
  set L : HPlane → ℂ := fun z => covLap A ex φ z with hL
  have hLc : ContinuousOn L (slab S) :=
    continuousOn_finsetSum _ fun j _ => (hcov j).continuousOn
  have hslice : ∀ t ∈ Ioo 0 S, Continuous fun x => L (t, x) := fun t ht =>
    continuous_slice_of_continuousOn_slab hLc ht
  have hLnorm : ∀ t ∈ Ioo 0 S, eLpNorm (fun x => L (t, x)) 2 volume ≤
      C * D * ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) := by
    intro t ht
    have h1 := (le_supNorm (g := parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) (1 + 1) 2 φ) ht).trans
      (le_self_add.trans (hC S X A φ 2 hS h hF le_rfl))
    have he : (-((2 : ℝ≥0∞)⁻¹).toReal) + ((1 + 1 : ℕ) : ℝ) / 2 = 1 / 2 := by
      rw [ENNReal.toReal_inv]
      norm_num
    rw [parNorm, he, ← hD] at h1
    have h2 : eLpNorm (fun x => L (t, x)) 2 volume ≤
        ∑ J : Fin (1 + 1) → Fin 2,
          eLpNorm (fun x => iterCovD A ex (List.ofFn J) φ (t, x)) 2 volume := by
      have h3 : (fun x => L (t, x)) =
          ∑ j : Fin 2, fun x => covD A (ex j) (covD A (ex j) φ) (t, x) := by
        funext x
        simp only [hL, covLap, Finset.sum_apply]
      rw [h3]
      refine (eLpNorm_sum_le one_le_two).trans ?_
      have hinj : Function.Injective (fun j : Fin 2 => (fun _ => j : Fin (1 + 1) → Fin 2)) :=
        fun a b hab => congrFun hab 0
      have h4 := Finset.sum_le_sum_of_subset
        (f := fun J : Fin (1 + 1) → Fin 2 =>
          eLpNorm (fun x => iterCovD A ex (List.ofFn J) φ (t, x)) 2 volume)
        (Finset.subset_univ (Finset.univ.image fun j : Fin 2 => (fun _ => j : Fin (1 + 1) → Fin 2)))
      rw [Finset.sum_image hinj.injOn] at h4
      exact h4
    have ht0 : 0 < t := ht.1
    calc eLpNorm (fun x => L (t, x)) 2 volume
        ≤ (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * ∑ J : Fin (1 + 1) → Fin 2,
            eLpNorm (fun x => iterCovD A ex (List.ofFn J) φ (t, x)) 2 volume) *
            ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),
            ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
          exact h2
      _ ≤ _ := mul_le_mul_left h1 _
  have hXm : AEStronglyMeasurable X.φ volume := by
    have := (X.weak_Dφ 0).2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at this
  have hφs : ∀ t ∈ Ioo 0 S, Continuous fun x => φ (t, x) := fun t ht =>
    continuous_slice_of_continuousOn_slab h.smooth.continuousOn ht
  refine eLpNorm_two_le_of_forall_closedBall ((hφs s hs).aestronglyMeasurable.sub hXm) fun n => ?_
  set K := Metric.closedBall (0 : Plane) n with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  set B : ℝ≥0∞ := (2 * C : ℝ≥0) * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * D with hB
  have hdiff : ∀ r ∈ Ioo 0 s,
      eLpNorm (fun x => φ (s, x) - φ (r, x)) 2 (volume.restrict K) ≤ B := by
    intro r hr
    have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs.2⟩
    have hsub : Icc r s ⊆ Ioo 0 S := fun t ht => ⟨hr.1.trans_le ht.1, ht.2.trans_lt hs.2⟩
    have hftc : ∀ x, φ (s, x) - φ (r, x) = ∫ t in Ioc r s, L (t, x) := by
      intro x
      have hd : ∀ t ∈ uIcc r s, HasDerivAt (fun τ => φ (τ, x)) (L (t, x)) t := by
        intro t ht
        rw [uIcc_of_le hr.2.le] at ht
        have hz : ((t, x) : HPlane) ∈ slab S := ⟨hsub ht, mem_univ _⟩
        have hdφ : DifferentiableAt ℝ φ (t, x) :=
          (h.smooth.contDiffAt ((isOpen_slab S).mem_nhds hz)).differentiableAt (by simp)
        have h0 : HasDerivAt (fun τ : ℝ => ((τ, x) : HPlane)) es t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
        have h1 := hdφ.hasFDerivAt.comp_hasDerivAt t h0
        have h2 : fderiv ℝ φ (t, x) es = L (t, x) := by
          have h3 := h.eq _ hz
          rw [parOp, covD_apply, h.caloric _ hz] at h3
          simpa [hL, sub_eq_zero] using h3
        rw [← h2]
        exact h1
      have hc : ContinuousOn (fun t => L (t, x)) (uIcc r s) := by
        rw [uIcc_of_le hr.2.le]
        exact hLc.comp (Continuous.prodMk_left x).continuousOn fun t ht => ⟨hsub ht, mem_univ _⟩
      rw [← intervalIntegral.integral_of_le hr.2.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    have hLm : AEStronglyMeasurable (fun q : ℝ × Plane => L q)
        ((volume.restrict (Ioc r s)).prod (volume.restrict K)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine (hLc.mono fun q hq => ?_).aestronglyMeasurable
        (measurableSet_Ioc.prod hKc.measurableSet)
      exact ⟨⟨hr.1.trans hq.1.1, hq.1.2.trans_lt hs.2⟩, mem_univ _⟩
    have h1 := Heat.eLpNorm_le_lintegral_eLpNorm (μ := volume.restrict K)
      (ν := volume.restrict (Ioc r s)) (f := fun x => φ (s, x) - φ (r, x))
      (W := fun t x => L (t, x)) (p := 2) ENNReal.one_lt_two ENNReal.ofNat_ne_top
      (memLp_restrict_of_continuous ((hφs s hs).sub (hφs r hrS)) hKc) hLm.eNorm
      (by
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
        exact (hslice t (hsub ⟨ht.1.le, ht.2⟩)).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [hftc x]
        exact eNorm_integral_le_lintegral_eNorm _)
    refine h1.trans ?_
    calc ∫⁻ t in Ioc r s, eLpNorm (fun x => L (t, x)) 2 (volume.restrict K)
        ≤ ∫⁻ t in Ioc r s, C * D * ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) :=
          setLIntegral_mono' measurableSet_Ioc fun t ht =>
            (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
              (hLnorm t (hsub ⟨ht.1.le, ht.2⟩))
      _ ≤ ∫⁻ t in Ioc 0 s, C * D * ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) :=
          lintegral_mono_set (Ioc_subset_Ioc_left hr.1.le)
      _ = C * D * ENNReal.ofReal (2 * s ^ (1 / 2 : ℝ)) := by
          rw [lintegral_const_mul _ (by fun_prop), ← setLIntegral_congr Ioo_ae_eq_Ioc,
            lintegral_rpow_neg_half hs.1.le]
      _ = B := by
          rw [hB, ENNReal.ofReal_mul zero_le_two, ENNReal.coe_mul, ENNReal.coe_ofNat,
            ENNReal.ofReal_ofNat]
          ring
  have htr := h.trace_φ K hKc
  have hlim : Tendsto (fun r => B + eLpNorm (fun x => φ (r, x) - X.φ x) 2 (volume.restrict K))
      (𝓝[>] 0) (𝓝 (B + 0)) := tendsto_const_nhds.add htr
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hs.1] with r hr
  have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs.2⟩
  have h3 : (fun x => φ (s, x) - X.φ x) =
      (fun x => φ (s, x) - φ (r, x)) + fun x => φ (r, x) - X.φ x := by
    funext x
    simp only [Pi.add_apply, sub_add_sub_cancel]
  change eLpNorm (fun x => φ (s, x) - X.φ x) 2 (volume.restrict K) ≤ _
  rw [h3]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add (hdiff r hr) le_rfl)

end Magnetic
