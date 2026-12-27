module

public import css_gwp.Caloric.PicardStep.Flow
import css_gwp.Magnetic.Heat.Smoothing
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smoothness of Duhamel integrals

For a smooth source `N` on the slab whose spatial derivatives are bounded on compact time intervals
and with `‖N(r)‖_p = O(r^{-3/4})`, the Duhamel integral is smooth, solves `∂_s D - ΔD = N`, and its
spatial derivatives are computed under the integral sign.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

/-- The hypotheses on the source of a Duhamel integral. -/
structure SrcData (S : ℝ) (p : ℝ≥0∞) (N : HPlane → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ N (slab S)
  low : ∀ T, 0 < T → T < S → ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Ioc 0 T,
    MemLp (fun y => N (r, y)) p volume ∧
      eLpNorm (fun y => N (r, y)) p volume ≤ ENNReal.ofReal (K * r ^ (-(3 / 4) : ℝ))
  high : ∀ (J : List (Fin 2)) (s₁ T : ℝ), 0 < s₁ → T < S →
    ∃ K : ℝ, ∀ r ∈ Icc s₁ T, ∀ x, ‖iterD ex J N (r, x)‖ ≤ K

/-- `e^{(s-r)Δ} ∂_J N(r)`. -/
@[expose] noncomputable def wD (N : HPlane → ℂ) (J : List (Fin 2)) (s r : ℝ) (x : Plane) : ℂ :=
  heat (s - r) (fun y => iterD ex J N (r, y)) x

/-- A linear map on the plane in coordinates. -/
theorem clm_eq_sum_proj (L : Plane →L[ℝ] ℂ) :
    L = ∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (L (e j)) := by
  ext v
  have hv : v = ∑ j : Fin 2, v j • e j := by
    ext i
    fin_cases i <;> simp [e, Fin.sum_univ_two]
  conv_lhs => rw [hv]
  simp [map_smul]

variable {S : ℝ} {p : ℝ≥0∞} {N : HPlane → ℂ}

private lemma slice_contDiff (hN : SrcData S p N) {r : ℝ} (hr : r ∈ Ioo 0 S)
    (J : List (Fin 2)) : ContDiff ℝ ∞ (fun y => iterD ex J N (r, y)) := by
  have h := contDiffOn_iterD (isOpen_Ioo.prod isOpen_univ) hN.smooth ex J
  exact h.comp_contDiff (contDiff_prodMk_right r) fun y => ⟨hr, mem_univ _⟩

private lemma slice_hasFDerivAt (hN : SrcData S p N) {r : ℝ} (hr : r ∈ Ioo 0 S)
    (J : List (Fin 2)) (x : Plane) :
    HasFDerivAt (fun y => iterD ex J N (r, y))
      (∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (iterD ex (j :: J) N (r, x))) x := by
  have h := ((slice_contDiff hN hr J).differentiable (by simp) x).hasFDerivAt
  refine h.congr_fderiv ((clm_eq_sum_proj _).trans (Finset.sum_congr rfl fun j _ => ?_))
  congr 1
  have h1 : (fun y => iterD ex J N (r, y)) = iterD e J (fun y => N (r, y)) :=
    funext fun y => iterD_slice hN.smooth hr J y
  rw [iterD_slice hN.smooth hr (j :: J) x, h1]
  rfl

private lemma family_clamp (hN : SrcData S p N) {s₁ T : ℝ} (h0 : 0 < s₁) (h1 : s₁ ≤ T)
    (hT : T < S) : Family fun J z => iterD ex J N (max s₁ (min z.1 T), z.2) := by
  have hc : ∀ σ : ℝ, max s₁ (min σ T) ∈ Icc s₁ T := fun σ =>
    ⟨le_max_left _ _, max_le h1 (min_le_right _ _)⟩
  have hc' : ∀ σ : ℝ, max s₁ (min σ T) ∈ Ioo 0 S := fun σ =>
    ⟨h0.trans_le (hc σ).1, (hc σ).2.trans_lt hT⟩
  refine ⟨fun J => ?_, fun J => ?_, fun J σ x => slice_hasFDerivAt hN (hc' σ) J x⟩
  · refine (contDiffOn_iterD (isOpen_Ioo.prod isOpen_univ) hN.smooth ex J).continuousOn
      |>.comp_continuous (g := iterD ex J N)
        (f := fun z : HPlane => (max s₁ (min z.1 T), z.2)) (by fun_prop)
        fun z => ⟨hc' _, mem_univ _⟩
  · obtain ⟨K, hK⟩ := hN.high J s₁ T h0 hT
    exact ⟨K, fun z => hK _ (hc _) _⟩

private lemma clamp_eq {s₁ σ T : ℝ} (h : σ ∈ Icc s₁ T) : max s₁ (min σ T) = σ := by
  rw [min_eq_left h.2, max_eq_right h.1]

private lemma wD_eq_heatP {s₁ T s r : ℝ} (hr : r ∈ Icc s₁ T) (hrs : r < s) (J : List (Fin 2))
    (x : Plane) :
    heatP (fun z => iterD ex J N (max s₁ (min z.1 T), z.2)) (s - r) r x = wD N J s r x := by
  rw [heatP_of_pos _ _ (sub_pos.2 hrs), wD]
  simp only [clamp_eq hr]

/-- `(r, x) ↦ e^{(s-r)Δ} ∂_J N(r) x` is continuous. -/
theorem continuousOn_wD (hN : SrcData S p N) {s : ℝ} (hs : s ∈ Ioo 0 S) (J : List (Fin 2)) :
    ContinuousOn (fun q : ℝ × Plane => wD N J s q.1 q.2) (Ioo 0 s ×ˢ univ) := by
  rintro ⟨r, x⟩ ⟨hr, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : r / 2 ≤ (r + s) / 2 := by linarith [hr.1, hr.2]
  have hT : (r + s) / 2 < S := by linarith [hr.2, hs.2]
  have hF := family_clamp hN (half_pos hr.1) h1 hT
  obtain ⟨K, hK⟩ := hF.bdd J
  have hc : Continuous fun q : ℝ × Plane =>
      heatP (fun z => iterD ex J N (max (r / 2) (min z.1 ((r + s) / 2)), z.2))
        (s - q.1) q.1 q.2 :=
    (continuous_heatP (hF.cont J) hK).comp
      (g := fun q : ℝ × ℝ × Plane =>
        heatP (fun z => iterD ex J N (max (r / 2) (min z.1 ((r + s) / 2)), z.2)) q.1 q.2.1 q.2.2)
      (f := fun q : ℝ × Plane => (s - q.1, q.1, q.2)) (by fun_prop)
  refine hc.continuousAt.congr ?_
  have hmem : Ioo (r / 2) ((r + s) / 2) ×ˢ (univ : Set Plane) ∈ 𝓝 (r, x) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith [hr.1]) (by linarith [hr.2])) univ_mem
  filter_upwards [hmem] with q hq
  exact wD_eq_heatP ⟨hq.1.1.le, hq.1.2.le⟩ (by linarith [hq.1.2, hr.2]) J q.2

private lemma continuousOn_wD_time (hN : SrcData S p N) {s : ℝ} (hs : s ∈ Ioo 0 S)
    (J : List (Fin 2)) (x : Plane) : ContinuousOn (fun r => wD N J s r x) (Ioo 0 s) :=
  (continuousOn_wD hN hs J).comp (g := fun q : ℝ × Plane => wD N J s q.1 q.2)
    (f := fun r => (r, x)) (by fun_prop) fun _ hr => ⟨hr, mem_univ _⟩

/-- `∂_J e^{tΔ} u = e^{tΔ} ∂_J u` for a smooth `u` with bounded derivatives. -/
theorem iterD_heat_comm {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u)
    (hb : ∀ J, ∃ K : ℝ, ∀ y, ‖iterD e J u y‖ ≤ K) {t : ℝ} (ht : 0 < t) (J : List (Fin 2)) :
    iterD e J (heat t u) = heat t (iterD e J u) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    change fderiv ℝ (iterD e J (heat t u)) x (e j) = _
    rw [ih]
    have hs : ContDiff ℝ ∞ (iterD e J u) :=
      contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hu.contDiffOn e J)
    obtain ⟨K, hK⟩ := hb J
    have hb' : ∀ i, ∃ K : ℝ, ∀ y, ‖fderiv ℝ (iterD e J u) y (e i)‖ ≤ K := fun i => hb (i :: J)
    choose K' hK' using hb'
    have hK'' : ∀ y, ‖fderiv ℝ (iterD e J u) y‖ ≤ 2 * ∑ i, |K' i| := fun y =>
      norm_fderiv_le_of_forall _ fun i => (hK' i y).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |K' i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)))
    exact fderiv_heat_of_contDiff (hs.of_le (WithTop.coe_le_coe.2 le_top)) hK hK'' ht x j

/-- A bound on `e^{(s-r)Δ} ∂_J N(r)` which is integrable in `r`. -/
theorem exists_bound_wD (hN : SrcData S p N) (hp : 1 ≤ p) {s : ℝ} (hs : s ∈ Ioo 0 S)
    (J : List (Fin 2)) : ∃ A K : ℝ, ∀ r ∈ Ioo 0 s, ∀ x,
      ‖wD N J s r x‖ ≤ A * r ^ (-(3 / 4) : ℝ) + K := by
  have hs2 : 0 < s / 2 := half_pos hs.1
  have hs2S : s / 2 < S := by linarith [hs.1, hs.2]
  obtain ⟨K, hK0, hK⟩ := hN.low (s / 2) hs2 hs2S
  obtain ⟨M, hM⟩ := hN.high J (s / 2) s hs2 hs.2
  obtain ⟨C, hC⟩ := eLpNorm_iterD_heat_le (F := ℂ) J.length
  set a : ℝ := (p⁻¹).toReal + (J.length : ℝ) / 2 with ha
  have ha0 : 0 ≤ a := add_nonneg ENNReal.toReal_nonneg (by positivity)
  refine ⟨C * (s / 2) ^ (-a) * K, |M|, fun r hr x => ?_⟩
  have hr0 := hr.1
  have hA0 : 0 ≤ (C : ℝ) * (s / 2) ^ (-a) * K :=
    mul_nonneg (mul_nonneg C.2 (Real.rpow_nonneg hs2.le _)) hK0
  have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs.2⟩
  rcases le_or_gt r (s / 2) with h | h
  · refine le_add_of_le_of_nonneg ?_ (abs_nonneg _)
    obtain ⟨hmem, hle⟩ := hK r ⟨hr.1, h⟩
    set u : Plane → ℂ := fun y => N (r, y) with hu
    have hus : ContDiff ℝ ∞ u := slice_contDiff hN hrS []
    have hsl : (fun y => iterD ex J N (r, y)) = iterD e J u :=
      funext fun y => iterD_slice hN.smooth hrS J y
    have hub : ∀ I, ∃ K : ℝ, ∀ y, ‖iterD e I u y‖ ≤ K := by
      intro I
      obtain ⟨M', hM'⟩ := hN.high I r r hr.1 hrS.2
      exact ⟨M', fun y => by
        rw [hu, ← iterD_slice hN.smooth hrS I y]
        exact hM' r ⟨le_rfl, le_rfl⟩ y⟩
    have ht : 0 < s - r := sub_pos.2 hr.2
    have hcomm : wD N J s r x = iterD e J (heat (s - r) u) x := by
      rw [wD, hsl, iterD_heat_comm hus hub ht J]
    have hadm : HeatAdm u := heatAdm_of_memLp hp hmem
    have h1 := hC J rfl ⊤ p u (s - r) hp le_top hmem ht
    have hexp : -((p⁻¹).toReal - ((⊤ : ℝ≥0∞)⁻¹).toReal) - (J.length : ℝ) / 2 = -a := by
      simp [ha]; ring
    rw [hexp] at h1
    have h2 := (eNorm_le_eLpNorm_top (contDiff_iterD_heat hadm J ht).continuous x).trans h1
    have h3 : (s - r) ^ (-a) ≤ (s / 2) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos hs2 (by linarith) (neg_nonpos.2 ha0)
    have h4 : ‖iterD e J (heat (s - r) u) x‖ₑ ≤
        ENNReal.ofReal (C * (s / 2) ^ (-a) * K * r ^ (-(3 / 4) : ℝ)) := by
      refine h2.trans ((mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal h3) _)
        hle).trans_eq ?_)
      rw [show (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ) by rw [ENNReal.ofReal_coe_nnreal],
        ← ENNReal.ofReal_mul C.coe_nonneg,
        ← ENNReal.ofReal_mul (mul_nonneg C.coe_nonneg (Real.rpow_nonneg hs2.le _))]
      congr 1
      ring
    rw [hcomm]
    rw [← ofReal_norm] at h4
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hA0 (Real.rpow_nonneg hr0.le _))).1 h4
  · refine le_add_of_nonneg_of_le (mul_nonneg hA0 (Real.rpow_nonneg hr0.le _)) ?_
    rw [wD, heat_eq_integral_scaled _ (sub_pos.2 hr.2)]
    refine (norm_integral_le_of_norm_le ((integrable_heatKernel one_pos).mul_const |M|)
      (Eventually.of_forall fun w => ?_)).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg zero_le_one w)]
      exact mul_le_mul_of_nonneg_left
        ((hM r ⟨h.le, hr.2.le⟩ _).trans (le_abs_self _)) (heatKernel_nonneg zero_le_one w)
    · rw [integral_mul_const, integral_heatKernel one_pos, one_mul]

private lemma intervalIntegrable_majorant (A K a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => A * r ^ (-(3 / 4) : ℝ) + K) volume a b :=
  ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul A).add
    intervalIntegrable_const

/-- `e^{(s-r)Δ} ∂_J N(r) x` is integrable in `r ∈ (0, s)`. -/
theorem intervalIntegrable_wD (hN : SrcData S p N) (hp : 1 ≤ p) {s : ℝ} (hs : s ∈ Ioo 0 S)
    (J : List (Fin 2)) (x : Plane) : IntervalIntegrable (fun r => wD N J s r x) volume 0 s := by
  obtain ⟨A, K, h⟩ := exists_bound_wD hN hp hs J
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le]
  have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).1
    (intervalIntegrable_majorant A K 0 s)
  refine h1.mono' ((continuousOn_wD_time hN hs J x).aestronglyMeasurable measurableSet_Ioo) ?_
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => h r hr x)

private lemma hasFDerivAt_wD (hN : SrcData S p N) {s r : ℝ} (hs : s ∈ Ioo 0 S)
    (hr : r ∈ Ioo 0 s) (J : List (Fin 2)) (x : Plane) :
    HasFDerivAt (fun y => wD N J s r y)
      (∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (wD N (j :: J) s r x)) x := by
  have hF := family_clamp hN hr.1 le_rfl (hr.2.trans hs.2)
  have h := hasFDerivAt_heatP hF J (s - r) r x
  have e1 : ∀ I y, heatP (fun z => iterD ex I N (max r (min z.1 r), z.2)) (s - r) r y =
      wD N I s r y := fun I y => wD_eq_heatP ⟨le_rfl, le_rfl⟩ hr.2 I y
  simpa only [e1] using h

/-- The spatial derivatives of a Duhamel integral are computed under the integral. -/
theorem iterD_duhamel (hN : SrcData S p N) (hp : 1 ≤ p) {s : ℝ} (hs : s ∈ Ioo 0 S)
    (J : List (Fin 2)) :
    iterD e J (fun y => duhamel N (s, y)) = fun x => ∫ r in (0 : ℝ)..s, wD N J s r x := by
  induction J with
  | nil =>
    funext x
    rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    rfl
  | cons j J ih =>
    funext x
    change fderiv ℝ (iterD e J fun y => duhamel N (s, y)) x (e j) = _
    rw [ih]
    have hb : ∀ i : Fin 2, ∃ A K : ℝ, ∀ r ∈ Ioo 0 s, ∀ x,
        ‖wD N (i :: J) s r x‖ ≤ A * r ^ (-(3 / 4) : ℝ) + K := fun i =>
      exists_bound_wD hN hp hs (i :: J)
    choose A K hAK using hb
    set F' : Plane → ℝ → Plane →L[ℝ] ℂ := fun y r => ∑ i,
      (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (wD N (i :: J) s r y) with hF'
    have hae : ∀ {P : ℝ → Prop}, (∀ r ∈ Ioo 0 s, P r) → ∀ᵐ r, r ∈ Set.uIoc 0 s → P r := by
      intro P h
      filter_upwards [Measure.ae_ne volume s] with r hr hr'
      rw [uIoc_of_le hs.1.le] at hr'
      exact h r ⟨hr'.1, lt_of_le_of_ne hr'.2 hr⟩
    have hF'm : AEStronglyMeasurable (F' x) (volume.restrict (Set.uIoc 0 s)) := by
      rw [uIoc_of_le hs.1.le, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
        (EuclideanSpace.proj (𝕜 := ℝ) i)).continuous).comp_aestronglyMeasurable
        ((continuousOn_wD_time hN hs (i :: J) x).aestronglyMeasurable measurableSet_Ioo)
    have key : HasFDerivAt (fun y => ∫ r in (0 : ℝ)..s, wD N J s r y)
        (∫ r in (0 : ℝ)..s, F' x r) x := by
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (bound := fun r => ∑ i : Fin 2, ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ *
          (A i * r ^ (-(3 / 4) : ℝ) + K i))
        (s := univ) univ_mem
        (Eventually.of_forall fun y => (intervalIntegrable_wD hN hp hs J y).def'.1)
        (intervalIntegrable_wD hN hp hs J x) hF'm
        (hae fun r hr y _ => ?_) ?_ (hae fun r hr y _ => hasFDerivAt_wD hN hs hr J y)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_left (hAK i r hr y) (norm_nonneg _)
      · have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := s) Finset.univ
          (f := fun (i : Fin 2) (r : ℝ) => ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ *
            (A i * r ^ (-(3 / 4) : ℝ) + K i))
          fun i _ => (intervalIntegrable_majorant _ _ _ _).const_mul _
        simpa only [Finset.sum_fn] using this
    have hint : ∀ i : Fin 2, IntervalIntegrable (fun r =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (wD N (i :: J) s r x)) volume 0 s := fun i =>
      ⟨(ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
          (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_comp
          (intervalIntegrable_wD hN hp hs (i :: J) x).1,
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
          (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_comp
          (intervalIntegrable_wD hN hp hs (i :: J) x).2⟩
    have hsum : ∫ r in (0 : ℝ)..s, F' x r = ∑ i,
        (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (∫ r in (0 : ℝ)..s, wD N (i :: J) s r x) := by
      rw [hF', intervalIntegral.integral_finsetSum fun i _ => hint i]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
        (EuclideanSpace.proj (𝕜 := ℝ) i)).intervalIntegral_comp_comm
        (intervalIntegrable_wD hN hp hs (i :: J) x)
    rw [key.fderiv, hsum]
    fin_cases j <;> simp [e, Fin.sum_univ_two]

section Smooth

variable {G : List (Fin 2) → HPlane → ℂ} {s₁ T : ℝ}

/-- The derivative in heat time of `V = volI G`. -/
private lemma hasDerivAt_volI (hG : Family G) (J : List (Fin 2)) {s : ℝ} (hs : s₁ < s)
    (x : Plane) : HasDerivAt (fun s => volI (G J) s₁ s x)
      (G J (s, x) + ∑ j, volI (G (j :: j :: J)) s₁ s x) s := by
  have hc : Continuous fun r => G J (r, x) + ∑ j, volI (G (j :: j :: J)) s₁ r x := by
    refine ((hG.cont J).comp (f := fun r : ℝ => (r, x)) (by fun_prop)).add
      (continuous_finsetSum _ fun j _ => ?_)
    exact (continuous_volI hG _).comp (g := fun z : HPlane => volI (G (j :: j :: J)) s₁ z.1 z.2)
      (f := fun r => (r, x)) (by fun_prop)
  refine (hc.integral_hasStrictDerivAt s₁ s).hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact volI_eq_integral hG J (le_of_lt ht) x

private lemma hasFDerivAt_volI_prod (hG : Family G) (J : List (Fin 2)) {z : HPlane}
    (hz : s₁ < z.1) :
    HasFDerivAt (fun z : HPlane => volI (G J) s₁ z.1 z.2)
      ((ContinuousLinearMap.fst ℝ ℝ Plane).smulRight
          (G J z + ∑ j, volI (G (j :: j :: J)) s₁ z.1 z.2) +
        ∑ j, ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).smulRight
          (volI (G (j :: J)) s₁ z.1 z.2)) z := by
  have hcV : ∀ I, Continuous fun z : HPlane => volI (G I) s₁ z.1 z.2 := continuous_volI hG
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := z)
    (f := fun s x => volI (G J) s₁ s x)
    (f₁ := fun s x => ContinuousLinearMap.toSpanSingleton ℝ
      (G J (s, x) + ∑ j, volI (G (j :: j :: J)) s₁ s x))
    (f₂ := fun s x => ∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
      (volI (G (j :: J)) s₁ s x))
    (by
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds (s := Prod.fst ⁻¹' Ioi s₁) hz]
        with v hv
      exact (hasDerivAt_volI hG J hv v.2).hasFDerivAt)
    (Eventually.of_forall fun v => hasFDerivAt_volI hG J v.1 v.2)
    (by
      refine (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ)).continuous.continuousAt.comp
        (((hG.cont J).add (continuous_finsetSum _ fun j _ => hcV _)).continuousAt))
    (by
      have hc2 : Continuous fun v : ℝ × Plane => ∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
          (volI (G (j :: J)) s₁ v.1 v.2) := by
        refine continuous_finsetSum _ fun j _ => ?_
        exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
          (EuclideanSpace.proj (𝕜 := ℝ) j)).continuous).comp (hcV (j :: J))
      exact hc2.continuousAt)
  refine h.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [Function.HasUncurry.uncurry, Fin.sum_univ_two]

private lemma contDiffOn_volI (hG : Family G) {Ω : Set HPlane} (hΩ : IsOpen Ω)
    (hΩs : ∀ z ∈ Ω, s₁ < z.1) (hs : ∀ J, ContDiffOn ℝ ∞ (G J) Ω) (J : List (Fin 2)) :
    ContDiffOn ℝ ∞ (fun z : HPlane => volI (G J) s₁ z.1 z.2) Ω := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing J with
  | zero => exact contDiffOn_zero.2 (continuous_volI hG J).continuousOn
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun z hz =>
      (hasFDerivAt_volI_prod hG J (hΩs z hz)).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun z hz => (hasFDerivAt_volI_prod hG J (hΩs z hz)).fderiv
    have h1 : ContDiffOn ℝ n (fun z : HPlane =>
        G J z + ∑ j, volI (G (j :: j :: J)) s₁ z.1 z.2) Ω :=
      ((hs J).of_le (WithTop.coe_le_coe.2 le_top)).add (ContDiffOn.sum fun j _ => ih _)
    refine (contDiffOn_const.smulRight h1).add (ContDiffOn.sum fun j _ => ?_)
    exact contDiffOn_const.smulRight (ih (j :: J))

end Smooth

/-- A Duhamel integral of an admissible source is smooth and solves the heat equation. -/
theorem duhamel_smooth (hN : SrcData S p N) (hp : 1 ≤ p) :
    ContDiffOn ℝ ∞ (duhamel N) (slab S) ∧
      ∀ z ∈ slab S, fderiv ℝ (duhamel N) z es - lap ex (duhamel N) z = N z := by
  have main : ∀ z ∈ slab S, ContDiffAt ℝ ∞ (duhamel N) z ∧
      fderiv ℝ (duhamel N) z es - lap ex (duhamel N) z = N z := by
    intro z hz
    have hz1 : z.1 ∈ Ioo 0 S := hz.1
    set s₁ := z.1 / 2 with hs₁
    set T := (z.1 + S) / 2 with hT'
    have h0 : 0 < s₁ := half_pos hz1.1
    have h1z : s₁ < z.1 := by rw [hs₁]; linarith [hz1.1]
    have hzT : z.1 < T := by rw [hT']; linarith [hz1.2]
    have hTS : T < S := by rw [hT']; linarith [hz1.2]
    have h1 : s₁ ≤ T := (h1z.trans hzT).le
    have hs₁S : s₁ ∈ Ioo 0 S := ⟨h0, h1z.trans hz1.2⟩
    set G : List (Fin 2) → HPlane → ℂ :=
      fun J w => iterD ex J N (max s₁ (min w.1 T), w.2) with hG'
    have hG : Family G := family_clamp hN h0 h1 hTS
    set f₀ : Plane → ℂ := fun y => duhamel N (s₁, y) with hf₀
    have hf₀eq : ∀ y, f₀ y = ∫ r in (0 : ℝ)..s₁, wD N [] s₁ r y := fun y =>
      congrFun (iterD_duhamel hN hp hs₁S []) y
    obtain ⟨A, K, hAK⟩ := exists_bound_wD hN hp hs₁S []
    have hf₀c : Continuous f₀ := by
      refine continuous_iff_continuousAt.2 fun y => ?_
      have h := iterD_duhamel hN hp hs₁S []
      change f₀ = _ at h
      rw [h]
      refine intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun r => A * r ^ (-(3 / 4) : ℝ) + K)
        (Eventually.of_forall fun x => (intervalIntegrable_wD hN hp hs₁S [] x).def'.1)
        (Eventually.of_forall fun x => ?_) (intervalIntegrable_majorant _ _ _ _) ?_
      · filter_upwards [Measure.ae_ne volume s₁] with r hr hr'
        rw [uIoc_of_le h0.le] at hr'
        exact hAK r ⟨hr'.1, lt_of_le_of_ne hr'.2 hr⟩ x
      · filter_upwards [Measure.ae_ne volume s₁] with r hr hr'
        rw [uIoc_of_le h0.le] at hr'
        have hr'' : r ∈ Ioo 0 s₁ := ⟨hr'.1, lt_of_le_of_ne hr'.2 hr⟩
        exact (hasFDerivAt_wD hN hs₁S hr'' [] y).continuousAt
    have hf₀b : ∀ y, ‖f₀ y‖ ≤ ∫ r in (0 : ℝ)..s₁, (A * r ^ (-(3 / 4) : ℝ) + K) := by
      intro y
      rw [hf₀eq]
      refine intervalIntegral.norm_integral_le_of_norm_le h0.le ?_
        (intervalIntegrable_majorant _ _ _ _)
      filter_upwards [Measure.ae_ne volume s₁] with r hr hr'
      exact hAK r ⟨hr'.1, lt_of_le_of_ne hr'.2 hr⟩ y
    have hadm : HeatAdm f₀ :=
      heatAdm_of_bound hf₀c.aestronglyMeasurable (Eventually.of_forall hf₀b)
    -- the splitting at time `s₁`
    have hsplit : ∀ s ∈ Ioo s₁ T, ∀ x,
        duhamel N (s, x) = heat (s - s₁) f₀ x + volI (G []) s₁ s x := by
      intro s hs x
      have hsS : s ∈ Ioo 0 S := ⟨h0.trans hs.1, hs.2.trans hTS⟩
      have hi := intervalIntegrable_wD hN hp hsS [] x
      have hi1 : IntervalIntegrable (fun r => wD N [] s r x) volume 0 s₁ :=
        hi.mono_set (by
          rw [uIcc_of_le h0.le, uIcc_of_le hsS.1.le]
          exact Icc_subset_Icc le_rfl hs.1.le)
      have hi2 : IntervalIntegrable (fun r => wD N [] s r x) volume s₁ s :=
        hi.mono_set (by
          rw [uIcc_of_le hs.1.le, uIcc_of_le hsS.1.le]
          exact Icc_subset_Icc h0.le le_rfl)
      have hd : duhamel N (s, x) = ∫ r in (0 : ℝ)..s, wD N [] s r x :=
        congrFun (iterD_duhamel hN hp hsS []) x
      rw [hd, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      congr 1
      swap
      · refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume s] with r hr hr'
        rw [uIoc_of_le hs.1.le] at hr'
        exact (wD_eq_heatP ⟨hr'.1.le, hr'.2.trans hs.2.le⟩ (lt_of_le_of_ne hr'.2 hr) [] x).symm
      have ht : 0 < s - s₁ := sub_pos.2 hs.1
      have hsg : ∀ r ∈ Ioo 0 s₁, wD N [] s r x = heat (s - s₁) (fun y => wD N [] s₁ r y) x := by
        intro r hr
        have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs₁S.2⟩
        obtain ⟨M, hM⟩ := hN.high [] r r hr.1 hrS.2
        have hu : HeatAdm (fun y => iterD ex [] N (r, y)) :=
          heatAdm_of_bound (slice_contDiff hN hrS []).continuous.aestronglyMeasurable
            (Eventually.of_forall fun y => hM r ⟨le_rfl, le_rfl⟩ y)
        have h := congrFun (heat_heat hu ht (sub_pos.2 hr.2)) x
        rw [show s - s₁ + (s₁ - r) = s - r by ring] at h
        exact h.symm
      have hint : Integrable (Function.uncurry fun (y : Plane) (r : ℝ) =>
          heatKernel (s - s₁) (x - y) • wD N [] s₁ r y)
          (volume.prod (volume.restrict (Ioo 0 s₁))) := by
        have hk : Integrable fun y => heatKernel (s - s₁) (x - y) :=
          (integrable_heatKernel ht).comp_sub_left x
        have hm : IntegrableOn (fun r : ℝ => A * r ^ (-(3 / 4) : ℝ) + K) (Ioo 0 s₁) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le h0.le).1
            (intervalIntegrable_majorant A K 0 s₁)
        refine (hk.mul_prod hm).mono' ?_ ?_
        · have hcw : ContinuousOn (fun q : Plane × ℝ => wD N [] s₁ q.2 q.1)
              (univ ×ˢ Ioo 0 s₁) :=
            (continuousOn_wD hN hs₁S []).comp (g := fun q : ℝ × Plane => wD N [] s₁ q.1 q.2)
              (f := Prod.swap) continuous_swap.continuousOn fun q hq => ⟨hq.2, mem_univ _⟩
          have h2 := hcw.aestronglyMeasurable (μ := volume.prod volume)
            (MeasurableSet.univ.prod measurableSet_Ioo)
          rw [← Measure.prod_restrict, Measure.restrict_univ] at h2
          have hkm : Continuous fun q : Plane × ℝ => heatKernel (s - s₁) (x - q.1) := by
            unfold heatKernel
            fun_prop
          exact hkm.aestronglyMeasurable.smul h2
        · rw [show (volume : Measure Plane) = volume.restrict univ by rw [Measure.restrict_univ],
            Measure.prod_restrict]
          refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)).2
            (Eventually.of_forall fun q hq => ?_)
          rw [Function.uncurry, norm_smul, Real.norm_of_nonneg (heatKernel_nonneg ht.le _)]
          exact mul_le_mul_of_nonneg_left (hAK _ hq.2 _) (heatKernel_nonneg ht.le _)
      have hsw := integral_integral_swap hint
      have hl : ∫ r in (0 : ℝ)..s₁, wD N [] s r x = ∫ r in Ioo 0 s₁, ∫ y,
          heatKernel (s - s₁) (x - y) • wD N [] s₁ r y := by
        rw [intervalIntegral.integral_of_le h0.le, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo hsg
      rw [hl, ← hsw, heat]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [integral_smul, hf₀eq, intervalIntegral.integral_of_le h0.le,
        integral_Ioc_eq_integral_Ioo]
    set Ω : Set HPlane := Ioo s₁ T ×ˢ univ with hΩ'
    have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
    have hzΩ : z ∈ Ω := ⟨⟨h1z, hzT⟩, mem_univ _⟩
    have hGs : ∀ J, ContDiffOn ℝ ∞ (G J) Ω := by
      intro J
      refine ((contDiffOn_iterD (isOpen_Ioo.prod isOpen_univ) hN.smooth ex J).mono
        (prod_mono (Ioo_subset_Ioo h0.le hTS.le) Subset.rfl)).congr fun w hw => ?_
      simp only [hG', clamp_eq (Ioo_subset_Icc_self hw.1)]
    have hV : ∀ J, ContDiffOn ℝ ∞ (fun w : HPlane => volI (G J) s₁ w.1 w.2) Ω :=
      contDiffOn_volI hG hΩ (fun w hw => hw.1.1) hGs
    have hH : ContDiffOn ℝ ∞ (fun w : HPlane => heat (w.1 - s₁) f₀ w.2) Ω := by
      exact (contDiffOn_heat hadm).comp (g := fun q : ℝ × Plane => heat q.1 f₀ q.2)
        (f := fun w : HPlane => (w.1 - s₁, w.2))
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
        fun w hw => ⟨sub_pos.2 hw.1.1, mem_univ _⟩
    have heq : EqOn (duhamel N)
        (fun w : HPlane => heat (w.1 - s₁) f₀ w.2 + volI (G []) s₁ w.1 w.2) Ω :=
      fun w hw => hsplit w.1 hw.1 w.2
    have hsm : ContDiffOn ℝ ∞ (duhamel N) Ω := (hH.add (hV [])).congr heq
    refine ⟨hsm.contDiffAt (hΩ.mem_nhds hzΩ), ?_⟩
    obtain ⟨s, x⟩ := z
    change s₁ < s at h1z
    change s < T at hzT
    have hsS : s ∈ Ioo 0 S := hz1
    have ht : 0 < s - s₁ := sub_pos.2 h1z
    have hDs : fderiv ℝ (duhamel N) (s, x) es =
        (∑ j, iterD e [j, j] (heat (s - s₁) f₀) x) +
          (G [] (s, x) + ∑ j, volI (G [j, j]) s₁ s x) := by
      have hd : HasDerivAt (fun t : ℝ => duhamel N (t, x))
          (fderiv ℝ (duhamel N) (s, x) es) s := by
        have h := ((hsm.contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by simp)).hasFDerivAt
        have hc : HasDerivAt (fun t : ℝ => ((t, x) : HPlane)) es s :=
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) s x).hasDerivAt
        exact h.comp_hasDerivAt s hc
      have h2 : HasDerivAt (fun t : ℝ => heat (t - s₁) f₀ x + volI (G []) s₁ t x)
          ((∑ j, iterD e [j, j] (heat (s - s₁) f₀) x) +
            (G [] (s, x) + ∑ j, volI (G [j, j]) s₁ s x)) s :=
        ((hasDerivAt_heat_time hadm ht x).comp_sub_const s s₁).add
          (hasDerivAt_volI hG [] h1z x)
      refine hd.unique (h2.congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds h1z hzT] with t ht'
      exact hsplit t ht' x
    have hlap : lap ex (duhamel N) (s, x) =
        (∑ j, iterD e [j, j] (heat (s - s₁) f₀) x) + ∑ j, volI (G [j, j]) s₁ s x := by
      have hsl : ∀ (f : HPlane → ℂ) (w : HPlane), DifferentiableAt ℝ f w → ∀ j,
          fderiv ℝ f w (ex j) = fderiv ℝ (fun y => f (w.1, y)) w.2 (e j) := by
        intro f w hf j
        have h := hf.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)
        change HasFDerivAt (fun y => f (w.1, y)) _ w.2 at h
        rw [h.fderiv]
        rfl
      have hV1 : ∀ (j : Fin 2) (J : List (Fin 2)),
          (fun y => fderiv ℝ (fun y => volI (G J) s₁ s y) y (e j)) =
            fun y => volI (G (j :: J)) s₁ s y := by
        intro j J
        funext y
        rw [(hasFDerivAt_volI hG J s y).fderiv]
        fin_cases j <;> simp [e, Fin.sum_univ_two]
      have hHs : ContDiff ℝ ∞ (heat (s - s₁) f₀) := contDiff_heat hadm ht
      have key : ∀ j : Fin 2,
          fderiv ℝ (fun w => fderiv ℝ (duhamel N) w (ex j)) (s, x) (ex j) =
            iterD e [j, j] (heat (s - s₁) f₀) x + volI (G [j, j]) s₁ s x := by
        intro j
        have hd1 : DifferentiableAt ℝ (fun w => fderiv ℝ (duhamel N) w (ex j)) (s, x) :=
          (((hsm.contDiffAt (hΩ.mem_nhds hzΩ)).fderiv_right (m := 1)
            (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).clm_apply
            (differentiableAt_const _)
        rw [hsl _ (s, x) hd1 j]
        have h1 : (fun y => fderiv ℝ (duhamel N) (s, y) (ex j)) =
            fun y => fderiv ℝ (heat (s - s₁) f₀) y (e j) + volI (G [j]) s₁ s y := by
          funext y
          have hyΩ : ((s, y) : HPlane) ∈ Ω := ⟨⟨h1z, hzT⟩, mem_univ _⟩
          rw [hsl (duhamel N) (s, y)
            ((hsm.contDiffAt (hΩ.mem_nhds hyΩ)).differentiableAt (by simp)) j]
          have h2 : (fun y => duhamel N (s, y)) =
              fun y => heat (s - s₁) f₀ y + volI (G []) s₁ s y :=
            funext fun y => hsplit s ⟨h1z, hzT⟩ y
          rw [h2, fderiv_fun_add (hHs.differentiable (by simp) y)
            (hasFDerivAt_volI hG [] s y).differentiableAt, _root_.add_apply,
            congrFun (hV1 j []) y]
        have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ (heat (s - s₁) f₀) y (e j)) x :=
          (((hHs.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
            one_ne_zero) x).clm_apply (differentiableAt_const _)
        change fderiv ℝ (fun y => fderiv ℝ (duhamel N) (s, y) (ex j)) x (e j) = _
        rw [h1, fderiv_fun_add hd2 (hasFDerivAt_volI hG [j] s x).differentiableAt,
          _root_.add_apply, congrFun (hV1 j [j]) x]
        rfl
      rw [lap, Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib]
    rw [hDs, hlap]
    have : G [] (s, x) = N (s, x) := by
      simp only [hG', clamp_eq (⟨h1z.le, hzT.le⟩ : s ∈ Icc s₁ T)]
      rfl
    rw [this]
    ring
  exact ⟨fun z hz => (main z hz).1.contDiffWithinAt, fun z hz => (main z hz).2⟩

end Magnetic
