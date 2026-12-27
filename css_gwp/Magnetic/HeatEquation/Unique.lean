module

public import css_gwp.Magnetic.LinearDefs
import css_gwp.Magnetic.HeatEquation.Potential
import css_gwp.Magnetic.ParabolicBochner
import css_gwp.Magnetic.Parabolic.MaxPrincipleKernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import css_gwp.Magnetic.HeatEquation.Trace

/-!
# Uniqueness for the linear heat equation in Tychonoff's class

`IsHeatSolution.unique`: two distributional solutions of `(∂_s - Δ)Φ = N`, `Φ|_{s=0} = Φ₀`, with
Gaussian growth coincide. The proof is by duality: on a short time interval the adjoint problem
`(-∂_s - Δ)u = g` is solved by the heat potential of `g`, which has Gaussian decay; long time
intervals are treated by restarting.

`ExpGrowth.gaussGrowth`: exponential growth implies Gaussian growth.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

/-! ### Null solutions -/

/-- `Φ` solves the heat equation on `[0, S) × ℝ²` with vanishing data and forcing. -/
private def IsNullSol (S : ℝ) (Φ : HPlane → ℂ) : Prop :=
  LocIntegrableToZero S Φ ∧ ∀ η : HPlane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    tsupport η ⊆ Iio S ×ˢ univ → ∫ z in slab S, (-fderiv ℝ η z es - lap ex η z) • Φ z = 0

private def GaussBd (c S : ℝ) (Φ : HPlane → ℂ) : Prop :=
  ∫⁻ z in slab S, ENNReal.ofReal (Real.exp (-c * ‖z.2‖ ^ 2)) * ‖Φ z‖ₑ < ⊤

private lemma measurableSet_slab (S : ℝ) : MeasurableSet (slab S) :=
  measurableSet_Ioo.prod MeasurableSet.univ

private lemma isOpen_slab (S : ℝ) : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ

private lemma aestronglyMeasurable_slab {S : ℝ} {Φ : HPlane → ℂ} (h : LocIntegrableToZero S Φ) :
    AEStronglyMeasurable Φ (volume.restrict (slab S)) := by
  have hU : slab S =
      ⋃ n : ℕ, Ioo 0 (S - 1 / ((n : ℝ) + 1)) ×ˢ Metric.closedBall (0 : Plane) n := by
    ext z
    simp only [slab, mem_prod, mem_Ioo, mem_univ, and_true, mem_iUnion, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨h0, h1⟩
      have h2 : ∀ᶠ n : ℕ in atTop, z.1 < S - 1 / ((n : ℝ) + 1) := by
        have h3 : Tendsto (fun n : ℕ => S - 1 / ((n : ℝ) + 1)) atTop (𝓝 (S - 0)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.const_sub S
        rw [sub_zero] at h3
        exact h3.eventually_const_lt h1
      obtain ⟨n, hn, hn'⟩ :=
        (h2.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖z.2‖)).exists
      exact ⟨n, ⟨h0, hn⟩, hn'⟩
    · rintro ⟨n, ⟨h0, h1⟩, -⟩
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨h0, by linarith only [h1, h2]⟩
  rw [hU, aestronglyMeasurable_iUnion_iff]
  intro n
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact (h _ (by linarith only [h2]) _ (isCompact_closedBall _ _)).aestronglyMeasurable

private lemma locallyIntegrableOn_slab {S : ℝ} {Φ : HPlane → ℂ} (h : LocIntegrableToZero S Φ) :
    LocallyIntegrableOn Φ (slab S) := by
  intro z hz
  obtain ⟨T, hzT, hTS⟩ := exists_between hz.1.2
  refine ⟨Ioo 0 T ×ˢ Metric.closedBall 0 (‖z.2‖ + 1), mem_nhdsWithin_of_mem_nhds ?_,
    h T hTS _ (isCompact_closedBall _ _)⟩
  refine prod_mem_nhds (Ioo_mem_nhds hz.1.1 hzT) (mem_of_superset
    (Metric.ball_mem_nhds z.2 one_pos) fun x hx => ?_)
  rw [mem_closedBall_zero_iff]
  have h1 := norm_le_norm_add_norm_sub' x z.2
  rw [Metric.mem_ball, dist_eq_norm] at hx
  linarith only [h1, hx]

/-- A compact set of times before `S` has an upper bound `T < S`. -/
private lemma exists_time_bound {S : ℝ} {κ : HPlane → ℝ} (hc : HasCompactSupport κ)
    (hs : tsupport κ ⊆ Iio S ×ˢ univ) (hS : 0 < S) :
    ∃ T, 0 < T ∧ T < S ∧ ∀ z ∈ tsupport κ, z.1 < T := by
  have h : ∃ M < S, ∀ z ∈ tsupport κ, z.1 ≤ M := by
    rcases (tsupport κ).eq_empty_or_nonempty with he | hne
    · exact ⟨0, hS, fun z hz => by simp [he] at hz⟩
    · obtain ⟨z, hz, hmax⟩ := hc.isCompact.exists_isMaxOn hne continuous_fst.continuousOn
      exact ⟨z.1, (hs hz).1, fun w hw => hmax hw⟩
  obtain ⟨M, hMS, hM⟩ := h
  obtain ⟨T, hT, hTS⟩ := exists_between (max_lt hMS hS)
  exact ⟨T, (le_max_right _ _).trans_lt hT, hTS,
    fun z hz => (hM z hz).trans_lt ((le_max_left _ _).trans_lt hT)⟩

/-- The derivatives of `χ(y) u(t, y)`. -/
private lemma backwardHeat_cutoff_mul {χ : Plane → ℝ} {u : HPlane → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hu : ContDiff ℝ 2 u) (z : HPlane) :
    -fderiv ℝ (fun w => χ w.2 * u w) z es - lap ex (fun w => χ w.2 * u w) z =
      χ z.2 * (-fderiv ℝ u z es - lap ex u z) -
        ∑ j, (2 * fderiv ℝ χ z.2 (e j) * fderiv ℝ u z (ex j) +
          u z * fderiv ℝ (fun y => fderiv ℝ χ y (e j)) z.2 (e j)) := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
  have hχd : Differentiable ℝ χ := hχ.differentiable two_ne_zero
  have hud : Differentiable ℝ u := hu.differentiable two_ne_zero
  have hχ' : ∀ j, Differentiable ℝ fun y => fderiv ℝ χ y (e j) := fun j =>
    ((hχ.fderiv_right h2.ge).clm_apply contDiff_const).differentiable one_ne_zero
  have hu' : ∀ j, Differentiable ℝ fun w => fderiv ℝ u w (ex j) := fun j =>
    ((hu.fderiv_right h2.ge).clm_apply contDiff_const).differentiable one_ne_zero
  have hsnd : ∀ (f : Plane → ℝ), Differentiable ℝ f → ∀ w v : HPlane,
      DifferentiableAt ℝ (fun w : HPlane => f w.2) w ∧
      fderiv ℝ (fun w : HPlane => f w.2) w v = fderiv ℝ f w.2 v.2 := by
    intro f hf w v
    have h : HasFDerivAt (fun w : HPlane => f w.2)
        ((fderiv ℝ f w.2).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) w :=
      (hf w.2).hasFDerivAt.comp w hasFDerivAt_snd
    exact ⟨h.differentiableAt, by rw [h.fderiv]; rfl⟩
  have hmul : ∀ (f : Plane → ℝ) (g : HPlane → ℝ), Differentiable ℝ f → Differentiable ℝ g →
      ∀ w v : HPlane, fderiv ℝ (fun w => f w.2 * g w) w v =
        f w.2 * fderiv ℝ g w v + g w * fderiv ℝ f w.2 v.2 := by
    intro f g hf hg w v
    rw [fderiv_fun_mul (hsnd f hf w v).1 (hg w), add_apply, smul_apply, smul_apply,
      (hsnd f hf w v).2]
    rfl
  have hsecond : ∀ j, fderiv ℝ (fun y => fderiv ℝ (fun w => χ w.2 * u w) y (ex j)) z (ex j) =
      χ z.2 * fderiv ℝ (fun w => fderiv ℝ u w (ex j)) z (ex j) +
        2 * fderiv ℝ χ z.2 (e j) * fderiv ℝ u z (ex j) +
        u z * fderiv ℝ (fun y => fderiv ℝ χ y (e j)) z.2 (e j) := by
    intro j
    have h : (fun y => fderiv ℝ (fun w => χ w.2 * u w) y (ex j)) =
        fun y => χ y.2 * fderiv ℝ u y (ex j) + fderiv ℝ χ y.2 (e j) * u y := by
      funext y
      rw [hmul χ u hχd hud, mul_comm (u y)]
      rfl
    have d1 : DifferentiableAt ℝ (fun y : HPlane => χ y.2 * fderiv ℝ u y (ex j)) z :=
      (hsnd χ hχd z 0).1.mul (hu' j z)
    have d2 : DifferentiableAt ℝ (fun y : HPlane => fderiv ℝ χ y.2 (e j) * u y) z :=
      (hsnd _ (hχ' j) z 0).1.mul (hud z)
    rw [h, fderiv_fun_add d1 d2, add_apply, hmul χ _ hχd (hu' j),
      hmul (fun y => fderiv ℝ χ y (e j)) u (hχ' j) hud]
    simp only [ex]
    ring
  have hes : fderiv ℝ (fun w => χ w.2 * u w) z es = χ z.2 * fderiv ℝ u z es := by
    rw [hmul χ u hχd hud]
    simp [es]
  simp only [lap, hsecond, hes, Fin.sum_univ_two]
  ring

/-- **Uniqueness on short time intervals**, by duality. -/
private lemma IsNullSol.ae_eq_zero_of_small {S c : ℝ} (hS : 0 < S)
    (hc : 4 * c * S < 1) {Φ : HPlane → ℂ} (h : IsNullSol S Φ) (hg : GaussBd c S Φ) :
    ∀ᵐ z ∂volume.restrict (slab S), Φ z = 0 := by
  have : (volume : Measure HPlane).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)
  rw [ae_restrict_iff' (measurableSet_slab S)]
  refine (isOpen_slab S).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrableOn_slab h.1) fun g hgs hgc hgt => ?_
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
  have hgt' : tsupport g ⊆ Iio S ×ˢ univ :=
    hgt.trans (prod_mono Ioo_subset_Iio_self Subset.rfl)
  obtain ⟨T, hT0, hTS, hT⟩ := exists_time_bound hgc hgt' hS
  have hg0 : ∀ z : HPlane, T ≤ z.1 → g z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => not_le.2 (hT z hm) hz
  set u := heatPot g with hu
  have hus : ContDiff ℝ ∞ u := contDiff_heatPot hgs hgc
  have hu2 : ContDiff ℝ 2 u := by exact_mod_cast contDiff_infty.1 hus 2
  have hu0 : ∀ z : HPlane, T ≤ z.1 → u z = 0 := fun z hz => heatPot_eq_zero hg0 hz
  -- Gaussian bounds for `u` and `∂_j u`
  obtain ⟨K0, hK0, hb0⟩ := exists_abs_heatPot_le hS hc hgs.continuous hgc
    fun z hz => hg0 z (hTS.le.trans hz)
  have hb : ∀ j, ∃ K : ℝ, 0 ≤ K ∧ ∀ z : HPlane, 0 ≤ z.1 →
      |fderiv ℝ u z (ex j)| ≤ K * Real.exp (-c * ‖z.2‖ ^ 2) := by
    intro j
    have hgs1 : ContDiff ℝ 1 g := hgs.of_le (by exact_mod_cast le_top)
    obtain ⟨K, hK, hb⟩ := exists_abs_heatPot_le hS hc
      (f := fun z => fderiv ℝ g z (ex j))
      ((hgs1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hgc.fderiv_apply ℝ (ex j)) fun z hz => by
        have hm : z ∉ tsupport g := fun hm => not_le.2 ((hT z hm).trans hTS) hz
        rw [fderiv_of_notMem_tsupport ℝ hm, zero_apply]
    exact ⟨K, hK, fun z hz => by rw [hu, fderiv_heatPot hgs hgc]; exact hb z hz⟩
  choose K1 hK1 hb1 using hb
  -- cutoffs
  obtain ⟨χ, C, hC, hχ⟩ := exists_spaceCutoff
  let θ : ContDiffBump (0 : ℝ) := ⟨S + 1, S + 2, by linarith, by linarith⟩
  have hθ1 : ∀ t ∈ Ioo (-1 : ℝ) (S + 1), θ t = 1 := fun t ht => by
    refine θ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ht.1], ht.2.le⟩
  have hint : Integrable (fun z => Real.exp (-c * ‖z.2‖ ^ 2) * ‖Φ z‖)
      (volume.restrict (slab S)) := by
    refine ⟨((show Continuous fun z : HPlane => Real.exp (-c * ‖z.2‖ ^ 2) by
      fun_prop).aestronglyMeasurable.mul (aestronglyMeasurable_slab h.1).norm), ?_⟩
    refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) hg
    rw [eNorm_mul, eNorm_norm, Real.eNorm_of_nonneg (Real.exp_nonneg _)]
  set I := ∫ z in slab S, Real.exp (-c * ‖z.2‖ ^ 2) * ‖Φ z‖ with hI
  set B : ℝ := ∑ j, (2 * C * K1 j + K0 * C) with hB
  have hbound : ∀ n : ℕ, (n : ℝ) ≥ 0 → (∀ z : HPlane, χ n z.2 * g z = g z) →
      ‖∫ z in slab S, g z • Φ z‖ ≤ B * I / ((n : ℝ) + 1) := by
    intro n _ hχg
    obtain ⟨hχs, hχc, -, -, -, hχ1, hχ2⟩ := hχ n
    have hχ2' : ContDiff ℝ 2 (χ n) := by exact_mod_cast contDiff_infty.1 hχs 2
    set η : HPlane → ℝ := fun z => θ z.1 * (χ n z.2 * u z) with hη
    have hηs : ContDiff ℝ ∞ η :=
      (θ.contDiff.comp contDiff_fst).mul ((hχs.comp contDiff_snd).mul hus)
    have hηc : HasCompactSupport η := by
      refine HasCompactSupport.intro (θ.hasCompactSupport.isCompact.prod hχc.isCompact)
        fun z hz => ?_
      rcases not_and_or.1 (fun hm => hz (mk_mem_prod hm.1 hm.2) :
          ¬(z.1 ∈ tsupport θ ∧ z.2 ∈ tsupport (χ n))) with h1 | h1
      · simp [hη, image_eq_zero_of_notMem_tsupport h1]
      · simp [hη, image_eq_zero_of_notMem_tsupport h1]
    have hηt : tsupport η ⊆ Iio S ×ˢ univ := by
      have h1 : tsupport η ⊆ {z : HPlane | z.1 ≤ T} := by
        refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_fst continuous_const)
        by_contra hzT
        exact hz (by simp [hη, hu0 z (not_le.1 hzT).le])
      exact fun z hz => ⟨lt_of_le_of_lt (h1 hz) hTS, mem_univ _⟩
    set err : HPlane → ℝ := fun z => ∑ j, (2 * fderiv ℝ (χ n) z.2 (e j) * fderiv ℝ u z (ex j) +
      u z * fderiv ℝ (fun y => fderiv ℝ (χ n) y (e j)) z.2 (e j)) with herr
    have hL : ∀ z ∈ slab S, -fderiv ℝ η z es - lap ex η z = g z - err z := by
      intro z hz
      have h1 : η =ᶠ[𝓝 z] fun w => χ n w.2 * u w := by
        have h3 : Ioo (-1 : ℝ) (S + 1) ∈ 𝓝 z.1 :=
          Ioo_mem_nhds (by linarith [hz.1.1]) (by linarith [hz.1.2])
        filter_upwards [(continuous_fst.tendsto z).eventually h3] with w hw
        simp only [hη, hθ1 _ hw, one_mul]
      have h4 : lap ex η z = lap ex (fun w => χ n w.2 * u w) z := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h5 : (fun y => fderiv ℝ η y (ex j)) =ᶠ[𝓝 z]
            fun y => fderiv ℝ (fun w => χ n w.2 * u w) y (ex j) := by
          filter_upwards [h1.eventuallyEq_nhds] with y hy
          rw [hy.fderiv_eq]
        rw [h5.fderiv_eq]
      rw [h1.fderiv_eq, h4, backwardHeat_cutoff_mul hχ2' hu2, hu, backwardHeat_heatPot hgs hgc,
        ← hu, hχg]
    have h0 := h.2 η hηs hηc hηt
    have i1 : IntegrableOn (fun z => (-fderiv ℝ η z es - lap ex η z) • Φ z) (slab S) :=
      integrableOn_smul_of_locIntegrableToZero hS h.1 (continuous_backwardHeat hηs)
        (hηc.of_isClosed_subset (isClosed_tsupport _) (tsupport_backwardHeat_subset η))
        ((tsupport_backwardHeat_subset η).trans hηt)
    have i2 : IntegrableOn (fun z => g z • Φ z) (slab S) :=
      integrableOn_smul_of_locIntegrableToZero hS h.1 hgs.continuous hgc hgt'
    have heq : ∫ z in slab S, g z • Φ z = ∫ z in slab S, err z • Φ z := by
      have h1 : ∫ z in slab S, err z • Φ z =
          ∫ z in slab S, (g z • Φ z - (-fderiv ℝ η z es - lap ex η z) • Φ z) := by
        refine setIntegral_congr_fun (measurableSet_slab S) fun z hz => ?_
        simp only [hL z hz, sub_smul, sub_sub_cancel]
      rw [h1, integral_sub i2 i1, h0, sub_zero]
    have herrb : ∀ z ∈ slab S, |err z| ≤
        B / ((n : ℝ) + 1) * Real.exp (-c * ‖z.2‖ ^ 2) := by
      intro z hz
      have hz0 : 0 ≤ z.1 := hz.1.1.le
      set E := Real.exp (-c * ‖z.2‖ ^ 2)
      have hCn : 0 ≤ C / ((n : ℝ) + 1) := by positivity
      have h1 : B / ((n : ℝ) + 1) * E = ∑ j, (2 * (C / ((n : ℝ) + 1)) * (K1 j * E) +
          (K0 * E) * (C / ((n : ℝ) + 1))) := by
        rw [hB, Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, herr]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hχ1 j z.2) zero_le_two) (hb1 j z hz0)
          (abs_nonneg _) (by positivity)
      · rw [abs_mul]
        exact mul_le_mul (hb0 z hz0) (hχ2 j z.2) (abs_nonneg _) (by positivity)
    rw [heq]
    refine (norm_integral_le_of_norm_le (hint.const_mul (B / ((n : ℝ) + 1))) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (measurableSet_slab S)] with z hz
      rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (herrb z hz) (norm_nonneg _)
    · rw [integral_const_mul, ← hI]; ring
  -- let `n → ∞`
  have hev : ∀ᶠ n : ℕ in atTop, ‖∫ z in slab S, g z • Φ z‖ ≤ B * I / ((n : ℝ) + 1) := by
    obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with n hn
    refine hbound n n.cast_nonneg fun z => ?_
    by_cases hz : g z = 0
    · simp [hz]
    have h1 := hR (subset_tsupport g hz)
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at h1
    rw [(hχ n).2.2.2.2.1 z.2 (by linarith [h1.2]), one_mul]
  have hlim : Tendsto (fun n : ℕ => B * I / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (B * I)
    rw [mul_zero] at h
    exact h.congr fun n => by ring
  have hzero : ∫ z in slab S, g z • Φ z = 0 :=
    norm_le_zero_iff.1 (ge_of_tendsto hlim hev)
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hgt hm), zero_smul]] at hzero

/-! ### Restarting the equation -/

private lemma IsNullSol.mono {S S' : ℝ} {Φ : HPlane → ℂ} (h : IsNullSol S Φ) (hS : S' ≤ S) :
    IsNullSol S' Φ := by
  refine ⟨fun T hT K hK => h.1 T (hT.trans_le hS) K hK, fun η hη hc ht => ?_⟩
  rw [← h.2 η hη hc (ht.trans (prod_mono (Iio_subset_Iio hS) Subset.rfl))]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_slab S)
    (prod_mono (Ioo_subset_Ioo_right hS) Subset.rfl) (fun z hz => ?_) |>.symm
  have h1 : z ∉ tsupport (fun w => -fderiv ℝ η w es - lap ex η w) := fun hm =>
    hz.2 ⟨⟨hz.1.1.1, (ht (tsupport_backwardHeat_subset η hm)).1⟩, mem_univ _⟩
  have h2 := image_eq_zero_of_notMem_tsupport h1
  rw [h2, zero_smul]

private lemma GaussBd.mono {c S S' : ℝ} {Φ : HPlane → ℂ} (h : GaussBd c S Φ) (hS : S' ≤ S) :
    GaussBd c S' Φ :=
  lt_of_le_of_lt (lintegral_mono_set (prod_mono (Ioo_subset_Ioo_right hS) Subset.rfl)) h

private lemma preimage_add_time (a S : ℝ) :
    (fun z : HPlane => z + (a, 0)) ⁻¹' (Ioo a S ×ˢ univ) = slab (S - a) := by
  ext z
  simp only [slab, mem_preimage, mem_prod, Prod.fst_add, mem_Ioo, mem_univ, and_true]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma GaussBd.shift {c S a : ℝ} {Φ : HPlane → ℂ} (h : GaussBd c S Φ) (ha : 0 ≤ a) :
    GaussBd c (S - a) (fun z => Φ (z + (a, 0))) := by
  have : (volume : Measure HPlane).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)
  have hmp := measurePreserving_add_right (volume : Measure HPlane) (a, 0)
  have h1 := hmp.setLIntegral_comp_preimage_emb
    (Homeomorph.addRight ((a, 0) : HPlane)).measurableEmbedding
    (fun z => ENNReal.ofReal (Real.exp (-c * ‖z.2‖ ^ 2)) * ‖Φ z‖ₑ) (Ioo a S ×ˢ univ)
  rw [preimage_add_time] at h1
  simp only [Prod.snd_add, add_zero] at h1
  unfold GaussBd
  rw [h1]
  exact lt_of_le_of_lt (lintegral_mono_set (prod_mono (Ioo_subset_Ioo_left ha) Subset.rfl)) h

/-- A null solution which vanishes on `(0, b) × ℝ²` can be restarted at any time `a < b`. -/
private lemma IsNullSol.shift {S a b : ℝ} {Φ : HPlane → ℂ} (h : IsNullSol S Φ) (ha : 0 < a)
    (hab : a < b) (h0 : ∀ᵐ z ∂volume.restrict (slab b), Φ z = 0) :
    IsNullSol (S - a) (fun z => Φ (z + (a, 0))) := by
  have : (volume : Measure HPlane).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)
  set a' : HPlane := (a, 0) with ha'
  have hmp := measurePreserving_add_right (volume : Measure HPlane) a'
  have hemb := (Homeomorph.addRight a').measurableEmbedding
  refine ⟨fun T hT K hK => ?_, fun η hη hc ht => ?_⟩
  · have h1 : IntegrableOn Φ (Ioo a (T + a) ×ˢ K) :=
      (h.1 (T + a) (by linarith) K hK).mono_set (prod_mono (Ioo_subset_Ioo_left ha.le) Subset.rfl)
    have h2 := (hmp.integrableOn_comp_preimage hemb).2 h1
    have h3 : (fun z : HPlane => z + a') ⁻¹' (Ioo a (T + a) ×ˢ K) = Ioo 0 T ×ˢ K := by
      ext z
      simp only [ha', mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, add_zero, mem_Ioo]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rwa [h3] at h2
  set θ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / (b - a)) with hθ
  set ζ : HPlane → ℝ := fun z => θ z.1 * η (z - a') with hζ
  have hba : 0 < b - a := sub_pos.2 hab
  have hζs : ContDiff ℝ ∞ ζ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_fst.sub contDiff_const).div_const _)).mul
      (hη.comp (contDiff_id.sub contDiff_const))
  have hηc' : HasCompactSupport fun z => η (z - a') :=
    hc.comp_homeomorph (Homeomorph.subRight a')
  have hζc : HasCompactSupport ζ := hηc'.mul_left
  have hζt : tsupport ζ ⊆ Iio S ×ˢ univ := by
    refine (tsupport_mul_subset_right (f := fun z : HPlane => θ z.1)
      (g := fun z => η (z - a'))).trans fun z hz => ?_
    have h1 : z - a' ∈ tsupport η := by
      have h2 := tsupport_comp_subset_preimage η (f := fun z : HPlane => z - a')
        (continuous_id.sub continuous_const)
      exact h2 hz
    have h3 : (z - a').1 < S - a := (ht h1).1
    rw [ha', Prod.fst_sub] at h3
    exact ⟨show z.1 < S by linarith, mem_univ _⟩
  have h1 := h.2 ζ hζs hζc hζt
  set Lη : HPlane → ℝ := fun w => -fderiv ℝ η w es - lap ex η w with hLη
  have h2 : ∫ z in slab S, (-fderiv ℝ ζ z es - lap ex ζ z) • Φ z =
      ∫ z in slab S, Lη (z - a') • Φ z := by
    refine integral_congr_ae ?_
    have hne : ∀ᵐ z : HPlane, z.1 ≠ b := by
      rw [ae_iff]
      have h3 : {z : HPlane | ¬z.1 ≠ b} = {b} ×ˢ univ := by
        ext z; simp
      rw [h3, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    rw [ae_restrict_iff' (measurableSet_slab b)] at h0
    filter_upwards [ae_restrict_mem (measurableSet_slab S), ae_restrict_of_ae h0,
      ae_restrict_of_ae hne] with z hz hz0 hzb
    rcases lt_or_gt_of_ne hzb with hlt | hgt
    · rw [hz0 ⟨⟨hz.1.1, hlt⟩, mem_univ _⟩, smul_zero, smul_zero]
    have h3 : ζ =ᶠ[𝓝 z] fun w => η (w - a') := by
      filter_upwards [(continuous_fst.tendsto z).eventually (eventually_gt_nhds hgt)] with w hw
      have h4 : θ w.1 = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div hba).2 (by linarith))
      simp only [hζ, h4, one_mul]
    have h4 : fderiv ℝ ζ z = fderiv ℝ η (z - a') := by
      rw [h3.fderiv_eq]
      exact fderiv_comp_sub a'
    have h5 : lap ex ζ z = lap ex η (z - a') := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h6 : (fun y => fderiv ℝ ζ y (ex j)) =ᶠ[𝓝 z]
          fun y => (fun w => fderiv ℝ η w (ex j)) (y - a') := by
        filter_upwards [h3.eventuallyEq_nhds] with y hy
        rw [hy.fderiv_eq, fderiv_comp_sub]
      rw [h6.fderiv_eq]
      exact congrArg (fun L : HPlane →L[ℝ] ℝ => L (ex j))
        (fderiv_comp_sub (𝕜 := ℝ) (f := fun w => fderiv ℝ η w (ex j)) (x := z) a')
    simp only [hLη, h4, h5]
  have h3 : ∫ z in slab S, Lη (z - a') • Φ z = ∫ z in Ioo a S ×ˢ univ, Lη (z - a') • Φ z := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (measurableSet_slab S).nullMeasurableSet
      (prod_mono (Ioo_subset_Ioo_left ha.le) Subset.rfl) ?_
    rw [ae_restrict_iff' (measurableSet_slab b)] at h0
    filter_upwards [h0] with z hz0 hz
    have h4 : z.1 ≤ a := by
      by_contra h5
      exact hz.2 ⟨⟨not_le.1 h5, hz.1.1.2⟩, mem_univ _⟩
    rw [hz0 ⟨⟨hz.1.1.1, h4.trans_lt hab⟩, mem_univ _⟩, smul_zero]
  have h4 := hmp.setIntegral_preimage_emb hemb (fun z => Lη (z - a') • Φ z) (Ioo a S ×ˢ univ)
  rw [preimage_add_time] at h4
  simp only [add_sub_cancel_right] at h4
  rw [h4, ← h3, ← h2]
  exact h1

/-- **Uniqueness of null solutions**, on any time interval. -/
private lemma IsNullSol.ae_eq_zero {c : ℝ} (hc : 0 < c) {S : ℝ} {Φ : HPlane → ℂ}
    (h : IsNullSol S Φ) (hg : GaussBd c S Φ) : ∀ᵐ z ∂volume.restrict (slab S), Φ z = 0 := by
  have : (volume : Measure HPlane).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure)
  set T : ℝ := 1 / (8 * c) with hT
  have hT0 : 0 < T := by positivity
  have hsmall : ∀ (S : ℝ) (Φ : HPlane → ℂ), IsNullSol S Φ → GaussBd c S Φ → S ≤ T →
      ∀ᵐ z ∂volume.restrict (slab S), Φ z = 0 := by
    intro S Φ h hg hST
    rcases le_or_gt S 0 with hS | hS
    · have h0 : slab S = ∅ := by
        rw [slab, Ioo_eq_empty (not_lt.2 hS), empty_prod]
      simp [h0]
    refine h.ae_eq_zero_of_small hS ?_ hg
    have h1 : 4 * c * T = 1 / 2 := by rw [hT]; field_simp; ring
    have h2 := mul_le_mul_of_nonneg_left hST (show 0 ≤ 4 * c by positivity)
    linarith only [h1, h2]
  have key : ∀ (n : ℕ) (S : ℝ) (Φ : HPlane → ℂ), IsNullSol S Φ → GaussBd c S Φ →
      S ≤ n * (T / 2) + T → ∀ᵐ z ∂volume.restrict (slab S), Φ z = 0 := by
    intro n
    induction n with
    | zero =>
      intro S Φ h hg hS
      exact hsmall S Φ h hg (by simpa using hS)
    | succ n ih =>
      intro S Φ h hg hS
      rcases le_or_gt S T with hST | hST
      · exact hsmall S Φ h hg hST
      have h0 := hsmall T Φ (h.mono hST.le) (hg.mono hST.le) le_rfl
      have ha : 0 < T / 2 := by positivity
      have h1 := ih (S - T / 2) _ (h.shift ha (by linarith) h0) (hg.shift ha.le) (by
        push_cast at hS; linarith only [hS])
      have h2 : ∀ᵐ z : HPlane, z ∈ Ioo (T / 2) S ×ˢ (univ : Set Plane) → Φ z = 0 := by
        have hmp := measurePreserving_add_right (volume : Measure HPlane) (-((T / 2, 0) : HPlane))
        rw [ae_restrict_iff' (measurableSet_slab _)] at h1
        filter_upwards [hmp.quasiMeasurePreserving.ae h1] with z hz hzm
        have h3 : z + -((T / 2, 0) : HPlane) ∈ slab (S - T / 2) := by
          refine ⟨⟨?_, ?_⟩, mem_univ _⟩
          · simpa [← sub_eq_add_neg] using hzm.1.1
          · simpa [← sub_eq_add_neg] using hzm.1.2
        have h4 := hz h3
        rwa [neg_add_cancel_right] at h4
      rw [ae_restrict_iff' (measurableSet_slab _)] at h0 ⊢
      filter_upwards [h0, h2] with z hz0 hz2 hz
      rcases lt_or_ge z.1 T with hlt | hge
      · exact hz0 ⟨⟨hz.1.1, hlt⟩, mem_univ _⟩
      · exact hz2 ⟨⟨by linarith, hz.1.2⟩, mem_univ _⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (S / (T / 2))
  refine key n S Φ h hg ?_
  rw [div_le_iff₀ (by positivity)] at hn
  linarith only [hn, hT0]

/-! ### The theorems -/

private lemma lintegral_gauss_mono {c c' S : ℝ} (h : c ≤ c') (Φ : HPlane → ℂ) :
    ∫⁻ z in slab S, ENNReal.ofReal (Real.exp (-c' * ‖z.2‖ ^ 2)) * ‖Φ z‖ₑ ≤
      ∫⁻ z in slab S, ENNReal.ofReal (Real.exp (-c * ‖z.2‖ ^ 2)) * ‖Φ z‖ₑ := by
  refine lintegral_mono fun z => mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    le_rfl
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _)

/-- **Uniqueness for the linear heat equation** in Tychonoff's class: two distributional solutions
of `(∂_s - Δ)Φ = N` on `[0, S) × ℝ²` with the same data and Gaussian growth agree. -/
theorem IsHeatSolution.unique {S : ℝ} {Φ₀ : Plane → ℂ} {N Φ Φ' : HPlane → ℂ}
    (h : IsHeatSolution S Φ₀ N Φ) (h' : IsHeatSolution S Φ₀ N Φ') (hg : GaussGrowth S Φ)
    (hg' : GaussGrowth S Φ') : Φ =ᵐ[volume.restrict (slab S)] Φ' := by
  rcases le_or_gt S 0 with hS | hS
  · have h0 : slab S = ∅ := by
      rw [slab, Ioo_eq_empty (not_lt.2 hS), empty_prod]
    rw [h0, Measure.restrict_empty, EventuallyEq, ae_zero]
    exact eventually_bot
  obtain ⟨c₁, h1⟩ := hg
  obtain ⟨c₂, h2⟩ := hg'
  set c := max (max c₁ c₂) 1 with hc
  have hc0 : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  have hd : IsNullSol S (fun z => Φ z - Φ' z) := by
    refine ⟨fun T hT K hK => (h.sol T hT K hK).sub (h'.sol T hT K hK), fun η hη hηc ht => ?_⟩
    have hi : ∀ Ψ : HPlane → ℂ, LocIntegrableToZero S Ψ →
        IntegrableOn (fun z => (-fderiv ℝ η z es - lap ex η z) • Ψ z) (slab S) := fun Ψ hΨ =>
      integrableOn_smul_of_locIntegrableToZero hS hΨ (continuous_backwardHeat hη)
        (hηc.of_isClosed_subset (isClosed_tsupport _) (tsupport_backwardHeat_subset η))
        ((tsupport_backwardHeat_subset η).trans ht)
    simp only [smul_sub]
    rw [integral_sub (hi Φ h.sol) (hi Φ' h'.sol), h.eq η hη hηc ht, h'.eq η hη hηc ht, sub_self]
  have hdg : GaussBd c S (fun z => Φ z - Φ' z) := by
    have b1 : GaussBd c S Φ := lt_of_le_of_lt
      (lintegral_gauss_mono ((le_max_left _ _).trans (le_max_left _ _)) Φ) h1
    have b2 : GaussBd c S Φ' := lt_of_le_of_lt
      (lintegral_gauss_mono ((le_max_right _ _).trans (le_max_left _ _)) Φ') h2
    have hm : AEMeasurable (fun z : HPlane => ENNReal.ofReal (Real.exp (-c * ‖z.2‖ ^ 2)) * ‖Φ z‖ₑ)
        (volume.restrict (slab S)) :=
      (show Measurable fun z : HPlane => ENNReal.ofReal (Real.exp (-c * ‖z.2‖ ^ 2)) by
        fun_prop).aemeasurable.mul (aestronglyMeasurable_slab h.sol).eNorm
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.2 ⟨b1, b2⟩)
    rw [← lintegral_add_left' hm]
    refine lintegral_mono fun z => ?_
    rw [← mul_add]
    exact mul_le_mul' le_rfl eNorm_sub_le
  filter_upwards [hd.ae_eq_zero hc0 hdg] with z hz
  exact sub_eq_zero.1 hz

/-- Exponential growth implies Gaussian growth. -/
theorem ExpGrowth.gaussGrowth {S : ℝ} {Φ : HPlane → ℂ} (h : ExpGrowth S Φ) : GaussGrowth S Φ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨1, ?_⟩
  have hle : ∀ z : HPlane, ENNReal.ofReal (Real.exp (-1 * ‖z.2‖ ^ 2)) * ‖Φ z‖ₑ ≤
      ENNReal.ofReal (Real.exp (c ^ 2 / 4)) *
        (ENNReal.ofReal (Real.exp (-c * ‖z.2‖)) * ‖Φ z‖ₑ) := by
    intro z
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl
    nlinarith only [sq_nonneg (‖z.2‖ - c / 2)]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc

end Magnetic
