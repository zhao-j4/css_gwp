module

public import css_gwp.Magnetic.Analysis.WeakDeriv.Mollify
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local smooth approximation of weak derivatives and the chain rule

* `HasWeakDeriv.exists_approx`: near a compact `K ⊆ Ω`, a function with a weak derivative is the
  limit of smooth functions, together with its derivative (`L^p(K)` and a.e. on `K`);
* `HasWeakDeriv.of_forall_isCompact_tendsto`: weak derivatives pass to local `L¹` limits;
* `HasWeakDeriv.comp_smooth`: the chain rule for `F ∘ Φ` with `F` of class `C¹`, `DF` bounded.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Convolution

public section

namespace Magnetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω : Set E} {v : E}

/-- Mollification commutes with weak differentiation at points well inside `Ω`. -/
theorem HasWeakDeriv.fderiv_moll_indicator {f g : E → F} (h : HasWeakDeriv Ω v f g) {S : Set E}
    (hS : IsCompact S) (hSΩ : S ⊆ Ω) {n : ℕ} {x : E}
    (hx : closedBall x (mollifierBump E n).rOut ⊆ S) :
    fderiv ℝ (moll n (S.indicator f)) x v = moll n (S.indicator g) x := by
  have hball : ball x (mollifierBump E n).rOut ⊆ S := ball_subset_closedBall.trans hx
  set ρ : E → ℝ := mollifier n with hρ
  have hρs : ContDiff ℝ ∞ ρ := contDiff_mollifier n
  have hρc : HasCompactSupport ρ := hasCompactSupport_mollifier n
  have hfi : LocallyIntegrable (S.indicator f) :=
    ((integrable_indicator_iff hS.measurableSet).2
      (h.1.integrableOn_compact_subset hSΩ hS)).locallyIntegrable
  set L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ with hL
  have h1 : HasFDerivAt (moll n (S.indicator f))
      ((fderiv ℝ ρ ⋆[L.precompL E, volume] (S.indicator f)) x) x :=
    hρc.hasFDerivAt_convolution_left L (hρs.of_le (by simp)) hfi x
  have hex := (hρc.fderiv ℝ).convolutionExists_left (L.precompL E)
    (hρs.continuous_fderiv (by simp)) hfi x
  rw [h1.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
  simp only [ContinuousLinearMap.precompL_apply, hL, ContinuousLinearMap.lsmul_apply]
  -- substitute `t = x - y`
  have h2 : ∫ t, fderiv ℝ ρ t v • S.indicator f (x - t) =
      ∫ y, fderiv ℝ ρ (x - y) v • S.indicator f y := by
    rw [← integral_sub_left_eq_self (fun y => fderiv ℝ ρ (x - y) v • S.indicator f y) volume x]
    simp only [sub_sub_cancel]
  have hts : tsupport ρ = closedBall 0 (mollifierBump E n).rOut :=
    (mollifierBump E n).tsupport_normed_eq
  have h2' : ∫ y, fderiv ℝ ρ (x - y) v • S.indicator f y = ∫ y, fderiv ℝ ρ (x - y) v • f y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · simp [indicator_of_mem hy]
    · have : x - y ∉ tsupport ρ := fun hc => hy (hx (by
        rw [hts] at hc
        simpa [dist_eq_norm, norm_sub_rev] using hc))
      have h0 : fderiv ℝ ρ (x - y) v = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun z => fderiv ℝ ρ z v) fun hc => this (tsupport_fderiv_apply_subset ℝ v hc)
      simp [h0]
  rw [h2, h2', moll_indicator_eq hball]
  have hψ : ContDiff ℝ ∞ (fun y => ρ (x - y)) := hρs.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport (fun y => ρ (x - y)) := hρc.comp_homeomorph (Homeomorph.subLeft x)
  have hψs : tsupport (fun y => ρ (x - y)) ⊆ Ω := by
    refine Subset.trans (fun y hy => ?_) (hx.trans hSΩ)
    have h3 : x - y ∈ tsupport ρ :=
      tsupport_comp_subset_preimage (f := fun y => x - y) ρ (by fun_prop) hy
    rw [hts] at h3
    simpa [dist_eq_norm, norm_sub_rev] using h3
  have hd : ∀ y, fderiv ℝ (fun y => ρ (x - y)) y v = -fderiv ℝ ρ (x - y) v := by
    intro y
    have : HasFDerivAt (fun y => ρ (x - y)) _ y :=
      ((hρs.differentiable (by simp)).differentiableAt (x := x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_sub x)
    rw [this.fderiv]
    simp
  have h3 := h.2.2 _ hψ hψc hψs
  simp only [hd, neg_smul, integral_neg] at h3
  exact neg_injective h3

/-- **Local smooth approximation.** If `g = ∂_v f` weakly on `Ω`, `f ∈ L^p_loc(Ω)` and
`g ∈ L^r_loc(Ω)` with `1 ≤ p, r < ∞`, then on every compact `K ⊆ Ω` there are smooth `u n` with
`u n → f` in `L^p(K)` and a.e. on `K`, and `∂_v (u n) → g` in `L^r(K)`. -/
theorem HasWeakDeriv.exists_approx [CompleteSpace F] (hΩ : IsOpen Ω) {f g : E → F}
    (h : HasWeakDeriv Ω v f g) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hr : 1 ≤ r) (hr' : r ≠ ⊤)
    (hf : ∀ L, IsCompact L → L ⊆ Ω → MemLp f p (volume.restrict L))
    (hg : ∀ L, IsCompact L → L ⊆ Ω → MemLp g r (volume.restrict L))
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ u : ℕ → E → F, (∀ n, ContDiff ℝ ∞ (u n)) ∧
      Tendsto (fun n => eLpNorm (fun x => u n x - f x) p (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (u n) x v - g x) r (volume.restrict K))
        atTop (𝓝 0) ∧
      ∀ᵐ x ∂volume.restrict K, Tendsto (fun n => u n x) atTop (𝓝 (f x)) := by
  obtain ⟨S, hS, hKS, hSΩ⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨δ, hδ, hδS⟩ := hK.exists_cthickening_subset_open isOpen_interior hKS
  have hKS' : K ⊆ S := hKS.trans interior_subset
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_rOut_mollifierBump (E := E)).eventually
    (Iio_mem_nhds hδ))
  have hball : ∀ n, ∀ x ∈ K, closedBall x (mollifierBump E (n + N)).rOut ⊆ S := fun n x hx =>
    (closedBall_subset_closedBall (hN (n + N) (Nat.le_add_left _ _)).le).trans
      ((closedBall_subset_cthickening hx δ).trans (hδS.trans interior_subset))
  have hfL : MemLp (S.indicator f) p volume :=
    (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).2 (hf S hS hSΩ)
  have hgL : MemLp (S.indicator g) r volume :=
    (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).2 (hg S hS hSΩ)
  have hsh : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨fun n => moll (n + N) (S.indicator f),
    fun n => contDiff_moll _ (hfL.locallyIntegrable hp), ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_eLpNorm_moll_sub hp hp' hfL).comp hsh) (fun n => zero_le) fun n => ?_
    refine (le_of_eq (eLpNorm_congr_ae ?_)).trans
      (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := K)))
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simp [indicator_of_mem (hKS' hx)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_eLpNorm_moll_sub hr hr' hgL).comp hsh) (fun n => zero_le) fun n => ?_
    refine (le_of_eq (eLpNorm_congr_ae ?_)).trans
      (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := K)))
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simp [indicator_of_mem (hKS' hx), h.fderiv_moll_indicator hS hSΩ (hball n x hx)]
  · filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae (ae_tendsto_moll (hfL.locallyIntegrable hp))] with x hx hlim
    rw [indicator_of_mem (hKS' hx)] at hlim
    exact hlim.comp hsh

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- Weak derivatives pass to local `L¹` limits: it suffices to approximate `(f, g)` in `L¹(K)` by
pairs with the weak derivative property, for each compact `K ⊆ Ω`. -/
theorem HasWeakDeriv.of_forall_isCompact_tendsto {f g : E → F}
    (hf : LocallyIntegrableOn f Ω) (hg : LocallyIntegrableOn g Ω)
    (H : ∀ K, IsCompact K → K ⊆ Ω → ∃ u w : ℕ → E → F, (∀ n, HasWeakDeriv Ω v (u n) (w n)) ∧
      Tendsto (fun n => ∫⁻ x in K, ‖u n x - f x‖ₑ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫⁻ x in K, ‖w n x - g x‖ₑ) atTop (𝓝 0)) :
    HasWeakDeriv Ω v f g := by
  refine ⟨hf, hg, fun ψ hψ hc hs => ?_⟩
  obtain ⟨u, w, huw, hu, hw⟩ := H (tsupport ψ) hc hs
  have key : ∀ {a : E → F} {an : ℕ → E → F}, LocallyIntegrableOn a Ω →
      (∀ n, LocallyIntegrableOn (an n) Ω) →
      Tendsto (fun n => ∫⁻ x in tsupport ψ, ‖an n x - a x‖ₑ) atTop (𝓝 0) →
      ∀ χ : E → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ tsupport ψ →
      Tendsto (fun n => ∫ x, χ x • an n x) atTop (𝓝 (∫ x, χ x • a x)) := by
    intro a an ha han hlim χ hχ hχc hχs
    refine tendsto_integral_of_L1 _
      (integrable_smul_of_tsupport_subset ha hχ hχc (hχs.trans hs)).1
      (Eventually.of_forall fun n =>
        integrable_smul_of_tsupport_subset (han n) hχ hχc (hχs.trans hs)) ?_
    obtain ⟨M, hM⟩ := hχ.bounded_above_of_compact_support hχc
    have h0 : Tendsto (fun n => ENNReal.ofReal M * ∫⁻ x in tsupport ψ, ‖an n x - a x‖ₑ) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => zero_le)
      fun n => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator hc.isClosed.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · rw [indicator_of_mem hx, ← smul_sub, eNorm_smul]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM x)
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hχs h)]
  have h1 := key hf (fun n => (huw n).1) hu (fun x => fderiv ℝ ψ x v)
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
    (tsupport_fderiv_apply_subset ℝ v)
  have h2 := key hg (fun n => (huw n).2.1) hw ψ hψ.continuous hc Subset.rfl
  exact tendsto_nhds_unique h1 (by simpa only [(huw _).2.2 ψ hψ hc hs] using h2.neg)

/-- **Weak chain rule.** Let `Φ ∈ L¹_loc(Ω)` have the weak derivative `Ψ = ∂_v Φ ∈ L¹_loc(Ω)` and
let `T` be of class `C¹` with bounded derivative. Then `∂_v (T ∘ Φ) = DT(Φ)[Ψ]` weakly on `Ω`. -/
theorem HasWeakDeriv.comp_smooth [CompleteSpace F] (hΩ : IsOpen Ω) {T : F → G}
    (hT : ContDiff ℝ 1 T) {C : ℝ} (hC : ∀ z, ‖fderiv ℝ T z‖ ≤ C) {Φ Ψ : E → F}
    (h : HasWeakDeriv Ω v Φ Ψ) :
    HasWeakDeriv Ω v (fun x => T (Φ x)) (fun x => fderiv ℝ T (Φ x) (Ψ x)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hdT : Continuous (fderiv ℝ T) := hT.continuous_fderiv (by simp)
  have hTc : Continuous fun q : F × F => fderiv ℝ T q.1 q.2 :=
    (hdT.comp continuous_fst).clm_apply continuous_snd
  have hLip : ∀ y z, ‖T y - T z‖ ≤ C * ‖y - z‖ := fun y z =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hT.differentiable (by simp) x) (fun x _ => hC x) (mem_univ _) (mem_univ _)
  have hΦm := h.1.aestronglyMeasurable
  have hΨm := h.2.1.aestronglyMeasurable
  have i1 : LocallyIntegrableOn (fun x => T (Φ x)) Ω := by
    refine locallyIntegrableOn_of_le
      ((locallyIntegrableOn_const ‖T 0‖).add (h.1.norm.smul C))
      (hT.continuous.comp_aestronglyMeasurable hΦm) (Eventually.of_forall fun x => ?_)
    have h1 := hLip (Φ x) 0
    rw [sub_zero] at h1
    calc ‖T (Φ x)‖ = ‖T 0 + (T (Φ x) - T 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖T 0‖ + C * ‖Φ x‖ := (norm_add_le _ _).trans (by gcongr)
  have i2 : LocallyIntegrableOn (fun x => fderiv ℝ T (Φ x) (Ψ x)) Ω := by
    refine locallyIntegrableOn_of_le (h.2.1.norm.smul C)
      (hTc.comp_aestronglyMeasurable (hΦm.prodMk hΨm)) (Eventually.of_forall fun x => ?_)
    exact (fderiv ℝ T (Φ x)).le_of_opNorm_le (hC _) _
  refine of_forall_isCompact_tendsto i1 i2 fun K hK hKΩ => ?_
  have hL1 : ∀ {a : E → F}, LocallyIntegrableOn a Ω → ∀ L, IsCompact L → L ⊆ Ω →
      MemLp a 1 (volume.restrict L) := fun ha L hL hLΩ =>
    memLp_one_iff_integrable.2 (ha.integrableOn_compact_subset hLΩ hL)
  obtain ⟨u, hu, huΦ, huΨ, hae⟩ := h.exists_approx hΩ le_rfl ENNReal.one_ne_top le_rfl
    ENNReal.one_ne_top (hL1 h.1) (hL1 h.2.1) hK hKΩ
  have hud : ∀ n, Continuous fun x => fderiv ℝ (u n) x v := fun n =>
    ((hu n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hΦK : AEStronglyMeasurable Φ (volume.restrict K) := hΦm.mono_set hKΩ
  have hΨK : AEStronglyMeasurable Ψ (volume.restrict K) := hΨm.mono_set hKΩ
  have huΦ' : Tendsto (fun n => ∫⁻ x in K, ‖u n x - Φ x‖ₑ) atTop (𝓝 0) :=
    huΦ.congr fun n => eLpNorm_one_eq_lintegral_eNorm
      ((hu n).continuous.aestronglyMeasurable.sub hΦK)
  have huΨ' : Tendsto (fun n => ∫⁻ x in K, ‖fderiv ℝ (u n) x v - Ψ x‖ₑ) atTop (𝓝 0) :=
    huΨ.congr fun n => eLpNorm_one_eq_lintegral_eNorm ((hud n).aestronglyMeasurable.sub hΨK)
  refine ⟨fun n x => T (u n x), fun n x => fderiv ℝ T (u n x) (fderiv ℝ (u n) x v),
    fun n => ?_, ?_, ?_⟩
  · -- the classical chain rule
    have hcomp : ContDiff ℝ 1 fun x => T (u n x) := hT.comp ((hu n).of_le (by simp))
    refine (hasWeakDeriv_of_contDiffOn hΩ hcomp.contDiffOn v).congr_right hΩ.measurableSet
      fun x _ => ?_
    have h1 := ((hT.differentiable (by simp) (u n x)).hasFDerivAt.comp x
      ((hu n).differentiable (by simp) x).hasFDerivAt).fderiv
    show fderiv ℝ (T ∘ u n) x v = _
    rw [h1]
    rfl
  · have h0 : Tendsto (fun n => ENNReal.ofReal C * ∫⁻ x in K, ‖u n x - Φ x‖ₑ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul huΦ' (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => zero_le)
      fun n => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal (hLip _ _)
  · -- split into the error of the derivative and the error of `DT`
    have h0 : Tendsto (fun n => ENNReal.ofReal C * ∫⁻ x in K, ‖fderiv ℝ (u n) x v - Ψ x‖ₑ) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul huΨ' (Or.inr ENNReal.ofReal_ne_top)
    have hm : ∀ n, AEStronglyMeasurable
        (fun x => fderiv ℝ T (u n x) (Ψ x) - fderiv ℝ T (Φ x) (Ψ x)) (volume.restrict K) :=
      fun n => (hTc.comp_aestronglyMeasurable
        ((hu n).continuous.aestronglyMeasurable.prodMk hΨK)).sub
          (hTc.comp_aestronglyMeasurable (hΦK.prodMk hΨK))
    have h1 : Tendsto (fun n => ∫⁻ x in K, ‖fderiv ℝ T (u n x) (Ψ x) - fderiv ℝ T (Φ x) (Ψ x)‖ₑ)
        atTop (𝓝 0) := by
      have hfin : ∫⁻ x in K, ENNReal.ofReal (2 * C) * ‖Ψ x‖ₑ ≠ ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (h.2.1.integrableOn_compact_subset hKΩ hK).2.ne
      have := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict K)
        (F := fun n x => ‖fderiv ℝ T (u n x) (Ψ x) - fderiv ℝ T (Φ x) (Ψ x)‖ₑ) (f := fun _ => 0)
        (fun x => ENNReal.ofReal (2 * C) * ‖Ψ x‖ₑ) (fun n => (hm n).eNorm)
        (fun n => Eventually.of_forall fun x => ?_) hfin ?_
      · simpa using this
      · beta_reduce
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
        linarith [(fderiv ℝ T (u n x)).le_of_opNorm_le (hC _) (Ψ x),
          (fderiv ℝ T (Φ x)).le_of_opNorm_le (hC _) (Ψ x)]
      · filter_upwards [hae] with x hx
        have h2 : Tendsto (fun n => fderiv ℝ T (u n x) (Ψ x) - fderiv ℝ T (Φ x) (Ψ x)) atTop
            (𝓝 0) := by
          rw [← sub_self (fderiv ℝ T (Φ x) (Ψ x))]
          exact (((hdT.clm_apply continuous_const).tendsto (Φ x)).comp hx).sub_const _
        simpa using h2.eNorm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h0.add h1) (fun n => zero_le) fun n => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right' _ (hm n).eNorm]
    refine lintegral_mono fun x => ?_
    calc ‖fderiv ℝ T (u n x) (fderiv ℝ (u n) x v) - fderiv ℝ T (Φ x) (Ψ x)‖ₑ
        = ‖fderiv ℝ T (u n x) (fderiv ℝ (u n) x v - Ψ x) +
            (fderiv ℝ T (u n x) (Ψ x) - fderiv ℝ T (Φ x) (Ψ x))‖ₑ := by
          rw [map_sub]; congr 1; abel
      _ ≤ ‖fderiv ℝ T (u n x) (fderiv ℝ (u n) x v - Ψ x)‖ₑ +
            ‖fderiv ℝ T (u n x) (Ψ x) - fderiv ℝ T (Φ x) (Ψ x)‖ₑ := eNorm_add_le _ _
      _ ≤ _ := by
          gcongr
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC0]
          exact ENNReal.ofReal_le_ofReal ((fderiv ℝ T (u n x)).le_of_opNorm_le (hC _) _)

end Magnetic
