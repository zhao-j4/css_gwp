module

public import css_gwp.Magnetic.Heat.HeatOp
public import css_gwp.Magnetic.LinearDefs
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Duhamel integrals of globally bounded sources

For a family `G J` of bounded continuous functions on `ℝ × ℝ²` with `∂_j G J = G (j :: J)`, the
integral `V(s, x) = ∫_{s₁}^s e^{(s-r)Δ} G(r) dr` is smooth, `∂_s V = G + V[ΔG]` and
`∂_j V = V[∂_j G]`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Interval

namespace Magnetic

open Heat

/-- `e^{τΔ} g(σ)` in the scaled form, which equals `g(σ)` for `τ ≤ 0`. -/
@[expose] noncomputable def heatP (g : HPlane → ℂ) (τ σ : ℝ) (x : Plane) : ℂ :=
  ∫ w, heatKernel 1 w • g (σ, x - Real.sqrt τ • w)

/-- `∫_{s₁}^s e^{(s-r)Δ} g(r) dr`. -/
@[expose] noncomputable def volI (g : HPlane → ℂ) (s₁ s : ℝ) (x : Plane) : ℂ :=
  ∫ r in s₁..s, heatP g (s - r) r x

/-- A family of bounded continuous functions closed under spatial differentiation. -/
structure Family (G : List (Fin 2) → HPlane → ℂ) : Prop where
  cont : ∀ J, Continuous (G J)
  bdd : ∀ J, ∃ K : ℝ, ∀ z, ‖G J z‖ ≤ K
  deriv : ∀ J (σ : ℝ) (x : Plane), HasFDerivAt (fun y => G J (σ, y))
    (∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (G (j :: J) (σ, x))) x

section

variable {g : HPlane → ℂ}

private lemma norm_scaled_le {K : ℝ} (hK : ∀ z, ‖g z‖ ≤ K) (τ σ : ℝ) (x w : Plane) :
    ‖heatKernel 1 w • g (σ, x - Real.sqrt τ • w)‖ ≤ heatKernel 1 w * K := by
  rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg zero_le_one w)]
  exact mul_le_mul_of_nonneg_left (hK _) (heatKernel_nonneg zero_le_one w)

private lemma integrable_scaled (hg : Continuous g) {K : ℝ} (hK : ∀ z, ‖g z‖ ≤ K) (τ σ : ℝ)
    (x : Plane) : Integrable fun w => heatKernel 1 w • g (σ, x - Real.sqrt τ • w) := by
  refine ((integrable_heatKernel one_pos).mul_const K).mono' ?_
    (Eventually.of_forall (norm_scaled_le hK τ σ x))
  exact (integrable_heatKernel one_pos).aestronglyMeasurable.smul
    (hg.comp (by fun_prop)).aestronglyMeasurable

/-- `heatP` is jointly continuous. -/
theorem continuous_heatP (hg : Continuous g) {K : ℝ} (hK : ∀ z, ‖g z‖ ≤ K) :
    Continuous fun q : ℝ × ℝ × Plane => heatP g q.1 q.2.1 q.2.2 := by
  refine continuous_of_dominated (bound := fun w => heatKernel 1 w * K) (fun q => ?_)
    (fun q => Eventually.of_forall (norm_scaled_le hK _ _ _))
    ((integrable_heatKernel one_pos).mul_const K) (Eventually.of_forall fun w => ?_)
  · exact (integrable_scaled hg hK _ _ _).aestronglyMeasurable
  · have hf : Continuous fun q : ℝ × ℝ × Plane => (q.2.1, q.2.2 - Real.sqrt q.1 • w) := by
      fun_prop
    have hc : Continuous fun q : ℝ × ℝ × Plane => g (q.2.1, q.2.2 - Real.sqrt q.1 • w) :=
      hg.comp hf
    exact hc.const_smul (heatKernel 1 w : ℝ)

theorem norm_heatP_le {K : ℝ} (hK : ∀ z, ‖g z‖ ≤ K) (τ σ : ℝ) (x : Plane) :
    ‖heatP g τ σ x‖ ≤ K := by
  refine (norm_integral_le_of_norm_le ((integrable_heatKernel one_pos).mul_const K)
    (Eventually.of_forall (norm_scaled_le hK τ σ x))).trans_eq ?_
  rw [integral_mul_const, integral_heatKernel one_pos, one_mul]

theorem heatP_of_pos (τ σ : ℝ) (hτ : 0 < τ) (x : Plane) :
    heatP g τ σ x = heat τ (fun y => g (σ, y)) x :=
  (heat_eq_integral_scaled (fun y => g (σ, y)) hτ x).symm

theorem heatP_zero (σ : ℝ) (x : Plane) : heatP g 0 σ x = g (σ, x) := by
  simp only [heatP, Real.sqrt_zero, zero_smul, sub_zero]
  rw [integral_smul_const, integral_heatKernel one_pos, one_smul]

end

variable {G : List (Fin 2) → HPlane → ℂ} {s₁ : ℝ}

private lemma continuous_heatP_line (hG : Family G) (J : List (Fin 2)) (s : ℝ) (x : Plane) :
    Continuous fun r => heatP (G J) (s - r) r x := by
  obtain ⟨K, hK⟩ := hG.bdd J
  exact (continuous_heatP (hG.cont J) hK).comp
    (g := fun q : ℝ × ℝ × Plane => heatP (G J) q.1 q.2.1 q.2.2)
    (f := fun r => (s - r, r, x)) (by fun_prop)

theorem continuous_volI (hG : Family G) (J : List (Fin 2)) :
    Continuous fun z : HPlane => volI (G J) s₁ z.1 z.2 := by
  obtain ⟨K, hK⟩ := hG.bdd J
  have h : Continuous (Function.uncurry fun (z : HPlane) (r : ℝ) => heatP (G J) (z.1 - r) r z.2) :=
    (continuous_heatP (hG.cont J) hK).comp
      (g := fun q : ℝ × ℝ × Plane => heatP (G J) q.1 q.2.1 q.2.2)
      (f := fun p : HPlane × ℝ => (p.1.1 - p.2, p.2, p.1.2)) (by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) h continuous_fst

/-- The spatial derivative of `heatP`. -/
theorem hasFDerivAt_heatP (hG : Family G) (J : List (Fin 2)) (τ σ : ℝ) (x : Plane) :
    HasFDerivAt (fun y => heatP (G J) τ σ y)
      (∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (heatP (G (j :: J)) τ σ x)) x := by
  choose K hK using hG.bdd
  set F' : Plane → Plane → Plane →L[ℝ] ℂ := fun y w => ∑ j,
    (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
      (heatKernel 1 w • G (j :: J) (σ, y - Real.sqrt τ • w)) with hF'
  have hF'c : ∀ y, Continuous (F' y) := by
    intro y
    refine continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous fun w => heatKernel 1 w • G (j :: J) (σ, y - Real.sqrt τ • w) := by
      have : Continuous (heatKernel 1) := by unfold heatKernel; fun_prop
      exact this.smul ((hG.cont _).comp (by fun_prop))
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
      (EuclideanSpace.proj (𝕜 := ℝ) j)).continuous).comp h1
  have key : HasFDerivAt (fun y => ∫ w, heatKernel 1 w • G J (σ, y - Real.sqrt τ • w))
      (∫ w, F' x w) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun w => ∑ j : Fin 2, ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ *
        (heatKernel 1 w * K (j :: J))) (s := univ) univ_mem
      (Eventually.of_forall fun y => (integrable_scaled (hG.cont J) (hK J) _ _ _).aestronglyMeasurable)
      (integrable_scaled (hG.cont J) (hK J) _ _ _) (hF'c x).aestronglyMeasurable
      (Eventually.of_forall fun w y _ => ?_) ?_ (Eventually.of_forall fun w y _ => ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_left (norm_scaled_le (hK _) τ σ y w) (norm_nonneg _)
    · exact integrable_finsetSum _ fun j _ =>
        ((integrable_heatKernel one_pos).mul_const _).const_mul _
    · have h1 := (hG.deriv J σ (y - Real.sqrt τ • w)).comp y
        ((hasFDerivAt_id y).sub_const (Real.sqrt τ • w))
      refine (h1.const_smul (heatKernel 1 w)).congr_fderiv ?_
      ext v
      simp [hF', Fin.sum_univ_two]
      ring
  refine key.congr_fderiv ?_
  have hint : ∀ j : Fin 2, Integrable fun w => (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
      (heatKernel 1 w • G (j :: J) (σ, x - Real.sqrt τ • w)) := fun j =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
      (EuclideanSpace.proj (𝕜 := ℝ) j)).integrable_comp
      (integrable_scaled (hG.cont _) (hK _) _ _ _)
  rw [hF', integral_finsetSum _ fun j _ => hint j]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
    (EuclideanSpace.proj (𝕜 := ℝ) j)).integral_comp_comm
    (integrable_scaled (hG.cont _) (hK _) _ _ _)

/-- `∂_j V[g] = V[∂_j g]`. -/
theorem hasFDerivAt_volI (hG : Family G) (J : List (Fin 2)) (s : ℝ) (x : Plane) :
    HasFDerivAt (fun y => volI (G J) s₁ s y)
      (∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (volI (G (j :: J)) s₁ s x)) x := by
  choose K hK using hG.bdd
  set F' : Plane → ℝ → Plane →L[ℝ] ℂ := fun y r => ∑ j,
    (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (heatP (G (j :: J)) (s - r) r y) with hF'
  have hF'c : ∀ y, Continuous (F' y) := fun y => continuous_finsetSum _ fun j _ =>
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
      (EuclideanSpace.proj (𝕜 := ℝ) j)).continuous).comp (continuous_heatP_line hG _ s y)
  have key : HasFDerivAt (fun y => ∫ r in s₁..s, heatP (G J) (s - r) r y)
      (∫ r in s₁..s, F' x r) x := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => ∑ j : Fin 2, ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ * K (j :: J))
      (s := univ) univ_mem
      (Eventually.of_forall fun y => (continuous_heatP_line hG J s y).aestronglyMeasurable)
      ((continuous_heatP_line hG J s x).intervalIntegrable _ _) (hF'c x).aestronglyMeasurable
      (Eventually.of_forall fun r _ y _ => ?_) intervalIntegrable_const
      (Eventually.of_forall fun r _ y _ => hasFDerivAt_heatP hG J (s - r) r y)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_left (norm_heatP_le (hK _) _ _ _) (norm_nonneg _)
  refine key.congr_fderiv ?_
  have hint : ∀ j : Fin 2, IntervalIntegrable (fun r => (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
      (heatP (G (j :: J)) (s - r) r x)) volume s₁ s := fun j =>
    (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
      (EuclideanSpace.proj (𝕜 := ℝ) j)).continuous).comp
      (continuous_heatP_line hG _ s x)).intervalIntegrable _ _
  rw [hF', intervalIntegral.integral_finsetSum fun j _ => hint j]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
    (EuclideanSpace.proj (𝕜 := ℝ) j)).intervalIntegral_comp_comm
    ((continuous_heatP_line hG _ s x).intervalIntegrable _ _)

/-- `∫₀^τ e^{tΔ} Δg dt = e^{τΔ} g - g`. -/
theorem integral_heatP_lap (hG : Family G) (J : List (Fin 2)) (σ : ℝ) (x : Plane) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    ∫ t in (0 : ℝ)..τ, ∑ j, heatP (G (j :: j :: J)) t σ x =
      heatP (G J) τ σ x - G J (σ, x) := by
  choose K hK using hG.bdd
  have hc : ∀ J, Continuous fun t => heatP (G J) t σ x := fun J =>
    (continuous_heatP (hG.cont J) (hK J)).comp
      (g := fun q : ℝ × ℝ × Plane => heatP (G J) q.1 q.2.1 q.2.2)
      (f := fun t => (t, σ, x)) (by fun_prop)
  have hsum : Continuous fun t => ∑ j : Fin 2, heatP (G (j :: j :: J)) t σ x :=
    continuous_finsetSum _ fun j _ => hc _
  rw [← heatP_zero (g := G J) σ x]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ (hc J).continuousOn
    (fun t ht => ?_) (hsum.intervalIntegrable _ _)
  have ht0 : 0 < t := ht.1
  have hadm : ∀ J, HeatAdm (fun y => G J (σ, y)) := fun J =>
    heatAdm_of_bound ((hG.cont J).comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => hK J _)
  have hd : ∀ (J : List (Fin 2)) (j : Fin 2),
      (fun y => fderiv ℝ (heat t (fun y => G J (σ, y))) y (e j)) =
        heat t (fun y => G (j :: J) (σ, y)) := by
    intro J j
    funext y
    have h1 : ∀ z, fderiv ℝ (fun y => G J (σ, y)) z (e j) = G (j :: J) (σ, z) := by
      intro z
      rw [(hG.deriv J σ z).fderiv]
      fin_cases j <;> simp [e, Fin.sum_univ_two]
    have hC1 : ContDiff ℝ 1 (fun y => G J (σ, y)) := by
      refine contDiff_one_iff_fderiv.2 ⟨fun z => (hG.deriv J σ z).differentiableAt, ?_⟩
      have : fderiv ℝ (fun y => G J (σ, y)) = fun z => ∑ j,
          (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (G (j :: J) (σ, z)) :=
        funext fun z => (hG.deriv J σ z).fderiv
      rw [this]
      exact continuous_finsetSum _ fun j _ =>
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ
          (EuclideanSpace.proj (𝕜 := ℝ) j)).continuous).comp ((hG.cont _).comp (by fun_prop))
    have hK' : ∀ z, ‖fderiv ℝ (fun y => G J (σ, y)) z‖ ≤
        ∑ j : Fin 2, ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ * K (j :: J) := by
      intro z
      rw [(hG.deriv J σ z).fderiv]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_left (hK _ _) (norm_nonneg _)
    rw [fderiv_heat_of_contDiff hC1 (fun z => hK J _) hK' ht0]
    simp only [h1]
  have h := hasDerivAt_heat_time (hadm J) ht0 x
  have e1 : ∀ j : Fin 2,
      fderiv ℝ (fun y => fderiv ℝ (heat t fun y => G J (σ, y)) y (e j)) x (e j) =
        heatP (G (j :: j :: J)) t σ x := by
    intro j
    rw [hd J j, heatP_of_pos t σ ht0]
    exact congrFun (hd (j :: J) j) x
  rw [Finset.sum_congr rfl fun j _ => e1 j] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht0] with t' ht'
  exact heatP_of_pos t' σ ht' x

/-- `V[g](s) = ∫_{s₁}^s (g(r) + V[Δg](r)) dr`. -/
theorem volI_eq_integral (hG : Family G) (J : List (Fin 2)) {s : ℝ} (hs : s₁ ≤ s) (x : Plane) :
    volI (G J) s₁ s x =
      ∫ r in s₁..s, (G J (r, x) + ∑ j, volI (G (j :: j :: J)) s₁ r x) := by
  choose K hK using hG.bdd
  set F : ℝ → ℝ → ℂ := fun r σ => ∑ j : Fin 2, heatP (G (j :: j :: J)) (r - σ) σ x with hF
  have hFc : Continuous (Function.uncurry F) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact (continuous_heatP (hG.cont _) (hK _)).comp
      (g := fun q : ℝ × ℝ × Plane => heatP (G (j :: j :: J)) q.1 q.2.1 q.2.2)
      (f := fun p : ℝ × ℝ => (p.1 - p.2, p.2, x)) (by fun_prop)
  have hV : ∀ r, ∑ j : Fin 2, volI (G (j :: j :: J)) s₁ r x = ∫ σ in s₁..r, F r σ := by
    intro r
    exact (intervalIntegral.integral_finsetSum fun j _ =>
      (continuous_heatP_line hG _ r x).intervalIntegrable _ _).symm
  set H : ℝ → ℝ → ℂ := fun r σ => if σ ≤ r then F r σ else 0 with hH
  have hHm : StronglyMeasurable (Function.uncurry H) :=
    StronglyMeasurable.ite (measurableSet_le measurable_snd measurable_fst)
      hFc.stronglyMeasurable stronglyMeasurable_const
  have hFb : ∀ r σ, ‖F r σ‖ ≤ ∑ j : Fin 2, K (j :: j :: J) := fun r σ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_heatP_le (hK _) _ _ _)
  have hHint : Integrable (Function.uncurry H)
      ((volume.restrict (Ι s₁ s)).prod (volume.restrict (Ι s₁ s))) := by
    have : IsFiniteMeasure (volume.restrict (Ι s₁ s)) :=
      ⟨by rw [Measure.restrict_apply_univ, uIoc_of_le hs]; exact measure_Ioc_lt_top⟩
    refine Integrable.of_bound hHm.aestronglyMeasurable (∑ j : Fin 2, K (j :: j :: J))
      (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hH]
    split_ifs
    · exact hFb _ _
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hFb p.1 p.2)
  have hL : ∫ r in s₁..s, ∫ σ in s₁..s, H r σ = ∫ r in s₁..s, ∫ σ in s₁..r, F r σ := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs] at hr
    exact intervalIntegral.integral_indicator (f := F r) hr
  have hR : ∫ σ in s₁..s, ∫ r in s₁..s, H r σ =
      ∫ σ in s₁..s, (heatP (G J) (s - σ) σ x - G J (σ, x)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun σ hσ => ?_)
    rw [uIoc_of_le hs] at hσ
    have h1 : ∫ r in s₁..s, H r σ = ∫ r in σ..s, F r σ := by
      rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hσ.2]
      have : (fun r => H r σ) = (Ici σ).indicator fun r => F r σ := by
        funext r
        simp [hH, indicator_apply]
      rw [this, setIntegral_indicator measurableSet_Ici, ← integral_Icc_eq_integral_Ioc]
      congr 2
      ext r
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · exact fun h => ⟨h.2, h.1.2⟩
      · intro h
        exact ⟨⟨hσ.1.trans_le h.1, h.2⟩, h.1⟩
    have h2 : ∫ r in σ..s, F r σ = ∫ t in (0 : ℝ)..(s - σ),
        ∑ j, heatP (G (j :: j :: J)) t σ x := by
      have := intervalIntegral.integral_comp_sub_right (a := σ) (b := s)
        (fun t => ∑ j, heatP (G (j :: j :: J)) t σ x) σ
      rw [sub_self] at this
      exact this
    exact h1.trans (h2.trans (integral_heatP_lap hG J σ x (by linarith [hσ.2])))
  have hsw : ∫ r in s₁..s, ∫ σ in s₁..s, H r σ = ∫ σ in s₁..s, ∫ r in s₁..s, H r σ := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hHint
  have hi1 : IntervalIntegrable (fun σ => heatP (G J) (s - σ) σ x) volume s₁ s :=
    (continuous_heatP_line hG J s x).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun σ => G J (σ, x)) volume s₁ s :=
    ((hG.cont J).comp (f := fun σ : ℝ => (σ, x)) (by fun_prop)).intervalIntegrable _ _
  rw [hL, hR, intervalIntegral.integral_sub hi1 hi2] at hsw
  have hVc : Continuous fun r => ∑ j : Fin 2, volI (G (j :: j :: J)) s₁ r x := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact (continuous_volI hG _).comp (g := fun z : HPlane => volI (G (j :: j :: J)) s₁ z.1 z.2)
      (f := fun r => (r, x)) (by fun_prop)
  rw [intervalIntegral.integral_add hi2 (hVc.intervalIntegrable _ _),
    intervalIntegral.integral_congr fun r _ => hV r, hsw, volI, add_sub_cancel]

end Magnetic
