module

public import css_gwp.Caloric.GaussTension.Basic

/-!
# The Duhamel formula for the Gauss tension field

`G(s) = e^{sΔ} Ḡ + ∫₀^s e^{(s-s')Δ} |𝐃φ(s')|² ds'` at every point of the slab, and the resulting
bound `‖G‖_∞ ≤ ‖Ḡ‖_∞ + C ‖𝐃φ̄‖₂²`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

variable {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}

/-- `‖𝐃_j φ(s)‖_∞ ≤ C s^{-1/2} ‖𝐃φ̄‖₂`, pointwise. -/
theorem exists_enorm_covD_le : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ s ∈ Ioo 0 S, ∀ j x,
    ‖covD A (ex j) φ (s, x)‖ₑ ≤
      C * (∑ j, eLpNorm (X.Dφ j) 2 volume) * ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C, hC⟩ := covD_smoothing 0
  refine ⟨C, fun S X A φ hS h hF s hs j x => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have h1 := (le_supNorm (g := parNorm A (-((⊤ : ℝ≥0∞)⁻¹).toReal) (0 + 1) ⊤ φ) hs).trans
    (le_self_add.trans (hC S X A φ ⊤ hS h hF le_top))
  have he : (-((⊤ : ℝ≥0∞)⁻¹).toReal) + ((0 + 1 : ℕ) : ℝ) / 2 = 1 / 2 := by simp
  rw [parNorm, he, ← hD] at h1
  have h2 : ‖covD A (ex j) φ (s, x)‖ₑ ≤ ∑ J : Fin (0 + 1) → Fin 2,
      eLpNorm (fun x => iterCovD A ex (List.ofFn J) φ (s, x)) ⊤ volume := by
    have hc := continuous_slice_of_continuousOn_slab (contDiffOn_covD_flow h j).continuousOn hs
    refine (eNorm_le_eLpNorm_top_of_continuous hc x).trans ?_
    exact Finset.single_le_sum (f := fun J : Fin (0 + 1) → Fin 2 =>
      eLpNorm (fun x => iterCovD A ex (List.ofFn J) φ (s, x)) ⊤ volume)
      (a := fun _ => j) (fun _ _ => zero_le) (Finset.mem_univ fun _ => j)
  have hs0 : 0 < s := hs.1
  calc ‖covD A (ex j) φ (s, x)‖ₑ
      = (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ‖covD A (ex j) φ (s, x)‖ₑ) *
          ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
          ← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_left ((mul_le_mul_right h2 _).trans h1) _

/-- `‖|𝐃φ(s)|²‖_{L¹} ≤ 2 M²` if `‖𝐃_j φ(s)‖₂ ≤ M`. -/
theorem lintegral_gaussSource_slice_le (h : IsCaloricFlow S X A φ) {M : ℝ≥0∞} {s : ℝ}
    (hs : s ∈ Ioo 0 S) (hb : ∀ j, eLpNorm (fun x => covD A (ex j) φ (s, x)) 2 volume ≤ M) :
    ∫⁻ x, ‖gaussSource A φ (s, x)‖ₑ ≤ 2 * M ^ 2 :=
  lintegral_enorm_gaussSource_slice_le h hs hb

/-- The slices of `|𝐃φ|²` are continuous. -/
theorem continuous_gaussSource_slice (h : IsCaloricFlow S X A φ) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    Continuous fun x => gaussSource A φ (s, x) :=
  continuous_slice_of_continuousOn_slab (contDiffOn_gaussSource h).continuousOn hs

/-- `|𝐃φ(s)|² ∈ L¹`. -/
theorem memLp_one_gaussSource_slice (h : IsCaloricFlow S X A φ) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    MemLp (fun x => gaussSource A φ (s, x)) 1 volume := by
  obtain ⟨M, hM, hb⟩ := h.bound_Dφ
  have hm := (continuous_gaussSource_slice h hs).aestronglyMeasurable (μ := volume)
  refine (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 ?_
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  exact (lintegral_gaussSource_slice_le h hs (hb s hs)).trans_lt
    (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top hM.lt_top))

/-- `|𝐃φ(s)|² ≤ 2 (C ‖𝐃φ̄‖₂)² / s` pointwise. -/
theorem exists_norm_gaussSource_le (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioo 0 S, ∀ x, ‖gaussSource A φ (s, x)‖ ≤ K / s := by
  obtain ⟨C, hC⟩ := exists_enorm_covD_le
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hDt : (C : ℝ≥0∞) * D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top X.dNorm_ne_top
  set c := ((C : ℝ≥0∞) * D).toReal with hc
  refine ⟨2 * c ^ 2, by positivity, fun s hs x => ?_⟩
  have hs0 : 0 < s := hs.1
  have h1 : ∀ j, ‖covD A (ex j) φ (s, x)‖ ≤ c * s ^ (-(1 / 2) : ℝ) := by
    intro j
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hDt ENNReal.ofReal_ne_top)
      (hC S X A φ hS h hF s hs j x)
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hc] at h2
  have h3 : (s ^ (-(1 / 2) : ℝ)) ^ 2 = s⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_neg_one]
    norm_num
  rw [gaussSource, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
  have h4 : ∀ j, ‖covD A (ex j) φ (s, x)‖ ^ 2 ≤ c ^ 2 / s := by
    intro j
    refine (pow_le_pow_left₀ (norm_nonneg _) (h1 j) 2).trans_eq ?_
    rw [mul_pow, h3, div_eq_mul_inv]
  calc _ ≤ c ^ 2 / s + c ^ 2 / s := add_le_add (h4 0) (h4 1)
    _ = 2 * c ^ 2 / s := by ring

/-- The Duhamel integral of `|𝐃φ|²` is continuous on the slab. -/
theorem continuousOn_duhamel_gaussSource (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) :
    ContinuousOn (duhamel (gaussSource A φ)) (slab S) := by
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  have hs₀ : z₀.1 ∈ Ioo 0 S := mem_slab.1 hz₀
  set s₀ := z₀.1 with hs₀def
  have hs0 : 0 < s₀ := hs₀.1
  set N := gaussSource A φ with hN
  set F : HPlane → ℝ → ℂ := fun z r =>
    (Ioo 0 z.1).indicator (fun r => heat (z.1 - r) (fun y => N (r, y)) z.2) r with hFdef
  have hduh : duhamel N = fun z => ∫ r, F z r := by
    funext z
    rw [duhamel, ← integral_indicator measurableSet_Ioo]
  rw [hduh]
  obtain ⟨K, hK0, hK⟩ := exists_norm_gaussSource_le hS h hF
  obtain ⟨M, hM, hb⟩ := h.bound_Dφ
  set L : ℝ := (2 * M ^ 2).toReal with hL
  set B : ℝ := (s₀ / 4)⁻¹ * L + 2 * K / s₀ with hB
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hMM : (2 * M ^ 2 : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hM)
  have hnhds : ∀ᶠ z : HPlane in 𝓝 z₀, z.1 ∈ Ioo (3 * s₀ / 4) (min (5 * s₀ / 4) S) := by
    refine continuous_fst.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ⟨?_, ?_⟩)
    · change 3 * s₀ / 4 < s₀
      linarith
    · change s₀ < min (5 * s₀ / 4) S
      exact lt_min (by linarith) hs₀.2
  refine continuousAt_of_dominated (bound := (Ioo 0 (5 * s₀ / 4)).indicator fun _ => B)
    ?_ ?_ ?_ ?_
  · filter_upwards [hnhds] with z hz
    have hzS : z.1 < S := hz.2.trans_le (min_le_right _ _)
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 ?_
    have hm : AEStronglyMeasurable (fun q : ℝ × Plane => heatKernel (z.1 - q.1) (z.2 - q.2) • N q)
        ((volume.restrict (Ioo 0 z.1)).prod (volume : Measure Plane)) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), Measure.prod_restrict,
        ← Measure.volume_eq_prod]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
      have hNc : ContinuousOn N (Ioo 0 z.1 ×ˢ univ) :=
        (contDiffOn_gaussSource h).continuousOn.mono
          (prod_mono (Ioo_subset_Ioo_right hzS.le) Subset.rfl)
      refine ContinuousOn.smul (f := fun q : ℝ × Plane => heatKernel (z.1 - q.1) (z.2 - q.2))
        ?_ hNc
      intro q hq
      have h1 : 0 < z.1 - q.1 := sub_pos.2 hq.1.2
      refine ContinuousAt.continuousWithinAt ?_
      have h2 : ContinuousAt (fun p : ℝ × Plane => heatKernel p.1 p.2) (z.1 - q.1, z.2 - q.2) :=
        contDiffOn_heatKernel.continuousOn.continuousAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨h1, mem_univ _⟩)
      exact h2.comp (f := fun q : ℝ × Plane => (z.1 - q.1, z.2 - q.2))
        (by fun_prop : Continuous fun q : ℝ × Plane => (z.1 - q.1, z.2 - q.2)).continuousAt
    exact hm.integral_prod_right'
  · filter_upwards [hnhds] with z hz
    have hzS : z.1 < S := hz.2.trans_le (min_le_right _ _)
    refine Eventually.of_forall fun r => ?_
    by_cases hr : r ∈ Ioo 0 z.1
    · have hr5 : r ∈ Ioo 0 (5 * s₀ / 4) :=
        ⟨hr.1, hr.2.trans (hz.2.trans_le (min_le_left _ _))⟩
      have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hzS⟩
      simp only [hFdef, indicator_of_mem hr, indicator_of_mem hr5]
      have ht : 0 < z.1 - r := sub_pos.2 hr.2
      rcases le_or_gt r (s₀ / 2) with hr2 | hr2
      · have h1 := norm_heat_le_of_memLp ht le_rfl (memLp_one_gaussSource_slice h hrS) z.2
        rw [show (-((1 : ℝ≥0∞)⁻¹).toReal) = -1 by simp, Real.rpow_neg_one] at h1
        have h2 : (eLpNorm (fun y => N (r, y)) 1 volume).toReal ≤ L := by
          refine ENNReal.toReal_mono hMM ?_
          rw [eLpNorm_one_eq_lintegral_eNorm
            (continuous_gaussSource_slice h hrS).aestronglyMeasurable]
          exact lintegral_gaussSource_slice_le h hrS (hb r hrS)
        have h3 : (z.1 - r)⁻¹ ≤ (s₀ / 4)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          linarith [hz.1]
        refine h1.trans ((mul_le_mul h3 h2 ENNReal.toReal_nonneg (by positivity)).trans ?_)
        exact le_add_of_nonneg_right (div_nonneg (mul_nonneg zero_le_two hK0) hs0.le)
      · have h1 : ∀ y, ‖N (r, y)‖ ≤ 2 * K / s₀ := by
          intro y
          refine (hK r hrS y).trans ?_
          rw [div_le_div_iff₀ hr.1 hs0]
          nlinarith only [hr2, hK0]
        refine (norm_heat_le_of_bound ht (Eventually.of_forall h1) z.2).trans ?_
        exact le_add_of_nonneg_left (mul_nonneg (by positivity) hL0)
    · simp only [hFdef, indicator_of_notMem hr, norm_zero]
      exact indicator_nonneg (fun _ _ => add_nonneg (mul_nonneg (by positivity) hL0)
        (div_nonneg (mul_nonneg zero_le_two hK0) hs0.le)) _
  · exact (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const measure_Ioo_lt_top.ne)
  · have hne : ∀ᵐ r : ℝ, r ≠ s₀ := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with r hr
    by_cases hr' : r ∈ Ioo 0 s₀
    · have hrS : r ∈ Ioo 0 S := ⟨hr'.1, hr'.2.trans hs₀.2⟩
      have hev : (fun z : HPlane => F z r) =ᶠ[𝓝 z₀]
          fun z => heat (z.1 - r) (fun y => N (r, y)) z.2 := by
        filter_upwards [continuous_fst.continuousAt.eventually_mem
          (isOpen_Ioi.mem_nhds (show r < z₀.1 from hr'.2))] with z hz
        simp only [hFdef]
        exact indicator_of_mem (show r ∈ Ioo 0 z.1 from ⟨hr'.1, hz⟩) _
      refine ContinuousAt.congr ?_ hev.symm
      have hadm := heatAdm_of_memLp le_rfl (memLp_one_gaussSource_slice h hrS)
      have h2 : ContinuousAt (fun q : ℝ × Plane => heat q.1 (fun y => N (r, y)) q.2)
          (z₀.1 - r, z₀.2) :=
        (contDiffOn_heat hadm).continuousOn.continuousAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨sub_pos.2 hr'.2, mem_univ _⟩)
      exact h2.comp (f := fun z : HPlane => (z.1 - r, z.2))
        (by fun_prop : Continuous fun z : HPlane => (z.1 - r, z.2)).continuousAt
    · have hev : (fun z : HPlane => F z r) =ᶠ[𝓝 z₀] fun _ => 0 := by
        rcases le_or_gt r 0 with h0 | h0
        · refine Eventually.of_forall fun z => ?_
          simp only [hFdef]
          exact indicator_of_notMem (show r ∉ Ioo 0 z.1 from fun hc => not_lt.2 h0 hc.1) _
        · have h1 : s₀ < r := lt_of_le_of_ne (not_lt.1 fun hc => hr' ⟨h0, hc⟩) hr.symm
          filter_upwards [continuous_fst.continuousAt.eventually_mem
            (isOpen_Iio.mem_nhds (show z₀.1 < r from h1))] with z hz
          simp only [hFdef]
          exact indicator_of_notMem (show r ∉ Ioo 0 z.1 from fun hc => lt_asymm hz hc.2) _
      exact continuousAt_const.congr hev.symm

/-- `G(s) = e^{sΔ} Ḡ + ∫₀^s e^{(s-s')Δ} |𝐃φ(s')|² ds'`. -/
theorem gaussField_eq_duhamel {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}
    (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) {z : HPlane}
    (hz : z ∈ slab S) :
    (gaussField A φ z : ℂ) = heat z.1 (fun x => (X.G x : ℂ)) z.2 +
      duhamel (fun w => ((∑ j, ‖covD A (ex j) φ w‖ ^ 2 : ℝ) : ℂ)) z := by
  change gaussC A φ z = heat z.1 (fun x => (X.G x : ℂ)) z.2 + duhamel (gaussSource A φ) z
  have hG : MemLp (fun x => (X.G x : ℂ)) ⊤ volume := X.memLp_G_top.ofReal
  set c : ℝ := 1 / (8 * S) with hc
  have hc0 : 0 < c := by positivity
  have hcS : 4 * c * S < 1 := by
    have : 4 * c * S = 1 / 2 := by
      rw [hc]; field_simp; norm_num
    rw [this]; norm_num
  have hN := integrableOn_gaussSource h
  have hsol : IsHeatSolution S (fun x => (X.G x : ℂ)) (gaussSource A φ) (gaussC A φ) := by
    refine isHeatSolution_of_hasTrace (hG.locallyIntegrable le_top) ?_
      ((contDiffOn_gaussC h).continuousOn.locallyIntegrableOn (measurableSet_slab S))
      (fun η hη hηc hηS => integral_gaussC_backwardHeat h hη hηc hηS) (hasTrace_gaussC h hS)
    intro T hT K _
    refine hN.mono_set fun w hw => ?_
    exact ⟨⟨hw.1.1, hw.1.2.trans hT⟩, mem_univ _⟩
  have h0 : Integrable fun y : Plane => Real.exp (-c * ‖y‖ ^ 2) • (X.G y : ℂ) := by
    have h1 : Integrable fun y : Plane => Real.exp (-c * ‖y‖ ^ 2) := by
      have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Plane) (b := c)
        (by simpa using hc0) 0 0
      refine this.norm.congr (Eventually.of_forall fun x => ?_)
      change ‖Complex.exp _‖ = _
      rw [Complex.norm_exp]
      congr 1
      simp [← Complex.ofReal_pow]
    exact h1.smul_of_top_left hG
  have hNw : IntegrableOn (fun w => Real.exp (-c * ‖w.2‖ ^ 2) • gaussSource A φ w) (slab S) := by
    have hm : AEStronglyMeasurable (fun w : HPlane => Real.exp (-c * ‖w.2‖ ^ 2))
        (volume.restrict (slab S)) :=
      (by fun_prop : Continuous fun w : HPlane => Real.exp (-c * ‖w.2‖ ^ 2)).aestronglyMeasurable
    refine Integrable.mono hN (hm.smul hN.1) (Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc0.le) (sq_nonneg _)
  have hae := hsol.eq_heat_add_duhamel hS hcS h0 hNw (gaussGrowth_gaussC hS h hF)
  have hcont : ContinuousOn
      (fun w : HPlane => heat w.1 (fun x => (X.G x : ℂ)) w.2 + duhamel (gaussSource A φ) w)
      (slab S) := by
    refine ContinuousOn.add ?_ (continuousOn_duhamel_gaussSource hS h hF)
    exact (contDiffOn_heat (heatAdm_of_memLp le_top hG)).continuousOn.mono
      (prod_mono Ioo_subset_Ioi_self Subset.rfl)
  exact Measure.eqOn_open_of_ae_eq hae (isOpen_slab S) (contDiffOn_gaussC h).continuousOn hcont hz

/-- `‖e^{(s-r)Δ} |𝐃φ(r)|²‖_∞ ≤ (‖r^{1/2} 𝐃φ(r)‖_∞)² / r`. -/
theorem enorm_heat_gaussSource_le_parNorm_sq {S s r : ℝ} {X : FEConfig}
    {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ} (h : IsCaloricFlow S X A φ)
    (hr : r ∈ Ioo 0 S) (hrs : r < s) (x : Plane) :
    ‖heat (s - r) (fun y => gaussSource A φ (r, y)) x‖ₑ ≤
      parNorm A (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ r ^ 2 * ENNReal.ofReal r⁻¹ := by
  have hr0 : 0 < r := hr.1
  set g := parNorm A (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ with hg
  set a : Fin 2 → ℝ≥0∞ := fun j => eLpNorm (fun x => covD A (ex j) φ (r, x)) ⊤ volume
    with ha
  have h4 : ∀ y, ‖gaussSource A φ (r, y)‖ₑ ≤ (∑ j, a j) ^ 2 := by
    intro y
    rw [enorm_gaussSource_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h6 : ∀ j, ‖covD A (ex j) φ (r, y)‖ₑ ≤ a j := fun j =>
      eNorm_le_eLpNorm_top_of_continuous (continuous_slice_of_continuousOn_slab
        (contDiffOn_covD_flow h j).continuousOn hr) y
    refine (add_le_add (pow_le_pow_left' (h6 0) 2) (pow_le_pow_left' (h6 1) 2)).trans ?_
    rw [add_sq]
    exact add_le_add le_self_add le_rfl
  have h7 : g r = ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * ∑ j, a j := by
    have he : (-((⊤ : ℝ≥0∞)⁻¹).toReal) + ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by simp
    rw [hg, parNorm, he]
    congr 1
  have h8 : g r ^ 2 * ENNReal.ofReal r⁻¹ = (∑ j, a j) ^ 2 := by
    rw [h7, mul_pow, mul_right_comm, ← ENNReal.ofReal_pow (Real.rpow_nonneg hr0.le _),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num [hr0.ne']
  rw [h8]
  refine (enorm_heat_le (s - r) (sub_nonneg.2 hrs.le) _ x).trans ?_
  exact heatL_le_of_ae_le (sub_pos.2 hrs) (Eventually.of_forall h4) x

/-- Uniform bound for `G`, with constant one in front of the data. -/
theorem gauss_Linfty : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig) (A : HPlane → HPlane →L[ℝ] ℝ)
    (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    supNorm (Ioo 0 S) (fun s => eLpNorm (fun x : Plane => gaussField A φ (s, x)) ⊤ volume) ≤
      eLpNorm X.G ⊤ volume + C * (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2 := by
  obtain ⟨C, hC⟩ := covD_strichartz (p := ⊤) ENNReal.ofNat_lt_top
  refine ⟨C ^ 2, fun S X A φ hS h hF => supNorm_le fun s hs => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hs0 : 0 < s := hs.1
  have hGm : AEStronglyMeasurable (fun x : Plane => gaussField A φ (s, x)) volume :=
    (continuous_slice_of_continuousOn_slab (contDiffOn_gaussField h).continuousOn
      hs).aestronglyMeasurable
  rw [eLpNorm_exponent_top hGm]
  refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
  have hz : ((s, x) : HPlane) ∈ slab S := ⟨hs, mem_univ _⟩
  have key := gaussField_eq_duhamel hS h hF hz
  change _ = _ + duhamel (gaussSource A φ) (s, x) at key
  have hGt : eLpNorm X.G ⊤ volume ≠ ⊤ := X.memLp_G_top.eLpNorm_ne_top
  have h1 : ‖heat s (fun y => (X.G y : ℂ)) x‖ₑ ≤ eLpNorm X.G ⊤ volume := by
    refine (enorm_heat_le_eLpNorm hs0 (q := ⊤) le_top
      X.memLp_G_top.ofReal.aestronglyMeasurable x).trans ?_
    rw [eLpNorm_congr_norm_ae X.memLp_G_top.ofReal.aestronglyMeasurable
      X.memLp_G_top.aestronglyMeasurable (Eventually.of_forall fun y => Complex.norm_real _)]
    simp
  have h2 : ‖duhamel (gaussSource A φ) (s, x)‖ₑ ≤ (C * D) ^ 2 := by
    set g := parNorm A (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ with hg
    have hgm : AEMeasurable g (volume.restrict (Ioo 0 S)) :=
      aemeasurable_parNorm h.ym.smooth h.smooth _ _ _
    have h3 : ∀ r ∈ Ioo 0 s, ‖heat (s - r) (fun y => gaussSource A φ (r, y)) x‖ₑ ≤
        g r ^ 2 * ENNReal.ofReal r⁻¹ := fun r hr => by
      rw [hg]
      exact enorm_heat_gaussSource_le_parNorm_sq h ⟨hr.1, hr.2.trans hs.2⟩ hr.2 x
    calc ‖duhamel (gaussSource A φ) (s, x)‖ₑ
        ≤ ∫⁻ r in Ioo 0 s, ‖heat (s - r) (fun y => gaussSource A φ (r, y)) x‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ r in Ioo 0 s, g r ^ 2 * ENNReal.ofReal r⁻¹ :=
          setLIntegral_mono' measurableSet_Ioo h3
      _ ≤ ∫⁻ r in Ioo 0 S, g r ^ 2 * ENNReal.ofReal r⁻¹ :=
          lintegral_mono_set (Ioo_subset_Ioo_right hs.2.le)
      _ = scaleNorm (Ioo 0 S) 2 g ^ 2 := by
          rw [scaleNorm_two_eq hgm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
      _ ≤ (C * D) ^ 2 := pow_le_pow_left' (hC S X A φ hS h hF) 2
  have h9 : ‖gaussField A φ (s, x)‖ₑ = ‖gaussC A φ (s, x)‖ₑ := by
    rw [gaussC, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  calc ‖gaussField A φ (s, x)‖ₑ = ‖gaussC A φ (s, x)‖ₑ := h9
    _ = ‖heat s (fun y => (X.G y : ℂ)) x + duhamel (gaussSource A φ) (s, x)‖ₑ :=
        congrArg _ key
    _ ≤ eLpNorm X.G ⊤ volume + (C * D) ^ 2 := (eNorm_add_le _ _).trans (add_le_add h1 h2)
    _ = eLpNorm X.G ⊤ volume + ↑(C ^ 2) * D ^ 2 := by rw [ENNReal.coe_pow, ← mul_pow]

end Magnetic
