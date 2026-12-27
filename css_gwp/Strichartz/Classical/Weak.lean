module

public import css_gwp.Strichartz.Classical.Paths
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import css_gwp.Picard.Path.Slices
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The weak form of `(i∂_t + Δ) u = N` for `H^∞` paths

Section 8 of the paper, Lemma 8.3. For `u ∈ C^∞([0, T]; H^∞)`, `N = (i∂_t + Δ) u`, a Schwartz
function `φ` and `t ∈ [0, T]`,
`⟨φ, u(t)⟩ = ⟨φ, u(0)⟩ + i (∫_0^t ⟨Δφ, u(s)⟩ ds - ∫_0^t ⟨φ, N(s)⟩ ds)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate SchwartzMap Laplacian InnerProductSpace
  LineDeriv

public section

namespace Magnetic

variable {T : ℝ} {f u : HPlane → ℂ}

/-- Pairing of a Schwartz function with a slice of an `H^∞` path. -/
private theorem classical_inner (hT : 0 < T) (hf : HinfPath T f) {t : ℝ} (ht : t ∈ Icc 0 T)
    (φ : 𝓢(Plane, ℂ)) :
    ⟪φ.toLp 2, classicalPath T f t⟫_ℂ = ∫ x, conj (φ x) * f (t, x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [φ.coeFn_toLp (p := 2) two_ne_zero, classicalPath_coeFn hT hf ht] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
  rfl

private theorem classical_integrable {a b : Plane → ℂ} (ha : MemLp a 2 volume)
    (hb : MemLp b 2 volume) : Integrable (fun x => conj (a x) * b x) volume :=
  MemLp.integrable_mul (p := 2) (q := 2) ha.star hb

/-- One integration by parts in the direction `e j`. -/
private theorem classical_ibp (φ : 𝓢(Plane, ℂ)) (j : Fin 2) {g : Plane → ℂ}
    (hg : Differentiable ℝ g) (h0 : MemLp g 2 volume)
    (h1 : MemLp (fun x => fderiv ℝ g x (e j)) 2 volume) :
    ∫ x, conj (φ x) * fderiv ℝ g x (e j) = - ∫ x, conj ((∂_{e j} φ) x) * g x := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hφ : MemLp φ 2 volume := φ.memLp 2 two_ne_zero
  have hφ' : MemLp (∂_{e j} φ : 𝓢(Plane, ℂ)) 2 volume :=
    (∂_{e j} φ : 𝓢(Plane, ℂ)).memLp 2 two_ne_zero
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume) (B := B)
    (f := φ) (g := g) (v := e j) (classical_integrable hφ' h0) (classical_integrable hφ h1)
    (classical_integrable hφ h0) (fun x _ => φ.differentiableAt) (fun x _ => hg x)

/-- Two integrations by parts in the direction `e j`. -/
private theorem classical_ibp_two (hT : 0 < T) (hu : HinfPath T u) {t : ℝ} (ht : t ∈ Icc 0 T)
    (φ : 𝓢(Plane, ℂ)) (j : Fin 2) :
    ∫ x, conj (φ x) * sderiv j (sderiv j u) (t, x) =
      ∫ x, conj ((∂_{e j} (∂_{e j} φ : 𝓢(Plane, ℂ))) x) * u (t, x) := by
  have h1 := hu.sderiv hT j
  have h2 := h1.sderiv hT j
  have hd : ∀ {g : HPlane → ℂ}, HinfPath T g → Differentiable ℝ fun x : Plane => g (t, x) :=
    fun hg => (contDiff_slice_closed hg.1 ht).differentiable (by simp)
  have a := classical_ibp φ j (hd h1) (classicalPath_memLp hT h1 ht)
    (classicalPath_memLp hT h2 ht)
  have b := classical_ibp (∂_{e j} φ) j (hd hu) (classicalPath_memLp hT hu ht)
    (classicalPath_memLp hT h1 ht)
  refine a.trans ?_
  refine (congrArg Neg.neg b).trans ?_
  exact neg_neg _

/-- The equation `∂_t u = i (Δu - N)` paired with a Schwartz function. -/
private theorem classical_inner_tderiv (hT : 0 < T) (hu : HinfPath T u) {t : ℝ}
    (ht : t ∈ Icc 0 T) (φ : 𝓢(Plane, ℂ)) :
    ⟪φ.toLp 2, classicalPath T (tderiv T u) t⟫_ℂ =
      Complex.I * (⟪(Δ φ).toLp 2, classicalPath T u t⟫_ℂ -
        ⟪φ.toLp 2, classicalPath T (classicalSrc T u) t⟫_ℂ) := by
  have ht' := hu.tderiv hT
  have h2 : ∀ j, HinfPath T (sderiv j (sderiv j u)) := fun j => (hu.sderiv hT j).sderiv hT j
  rw [classical_inner hT ht' ht, classical_inner hT hu ht,
    classical_inner hT (classicalSrc_hinfPath hT hu) ht]
  have hφ : MemLp φ 2 volume := φ.memLp 2 two_ne_zero
  have iT : Integrable (fun x => conj (φ x) * tderiv T u (t, x)) volume :=
    classical_integrable hφ (classicalPath_memLp hT ht' ht)
  have i2 : ∀ j, Integrable (fun x => conj (φ x) * sderiv j (sderiv j u) (t, x)) volume :=
    fun j => classical_integrable hφ (classicalPath_memLp hT (h2 j) ht)
  have hsrc : ∫ x, conj (φ x) * classicalSrc T u (t, x) =
      Complex.I * (∫ x, conj (φ x) * tderiv T u (t, x)) +
        ((∫ x, conj (φ x) * sderiv 0 (sderiv 0 u) (t, x)) +
          ∫ x, conj (φ x) * sderiv 1 (sderiv 1 u) (t, x)) := by
    rw [← integral_const_mul, ← integral_add (i2 0) (i2 1),
      ← integral_add (iT.const_mul _)]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [classicalSrc]
      ring
    · exact (i2 0).add (i2 1)
  have hD : ∀ j : Fin 2, Integrable
      (fun x => conj ((∂_{e j} (∂_{e j} φ : 𝓢(Plane, ℂ))) x) * u (t, x)) volume := fun j =>
    classical_integrable ((∂_{e j} (∂_{e j} φ : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ)).memLp 2 two_ne_zero)
      (classicalPath_memLp hT hu ht)
  have hlap : ∫ x, conj ((Δ φ) x) * u (t, x) =
      (∫ x, conj (φ x) * sderiv 0 (sderiv 0 u) (t, x)) +
        ∫ x, conj (φ x) * sderiv 1 (sderiv 1 u) (t, x) := by
    rw [classical_ibp_two hT hu ht φ 0, classical_ibp_two hT hu ht φ 1,
      ← integral_add (hD 0) (hD 1)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hb : ∀ i, EuclideanSpace.basisFun (Fin 2) ℝ i = e i := fun i => by
      rw [EuclideanSpace.basisFun_apply]
      rfl
    simp only [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ),
      Fin.sum_univ_two, hb, add_apply, map_add]
    ring
  rw [hlap, hsrc]
  linear_combination (∫ x, conj (φ x) * tderiv T u (t, x)) * Complex.I_mul_I

/-- `⟨φ, u(t)⟩ - ⟨φ, u(0)⟩ = ∫_0^t ⟨φ, ∂_t u(s)⟩ ds`. -/
private theorem classical_ftc (hT : 0 < T) (hu : HinfPath T u) {t : ℝ} (ht : t ∈ Icc 0 T)
    (φ : 𝓢(Plane, ℂ)) :
    ⟪φ.toLp 2, classicalPath T u t⟫_ℂ - ⟪φ.toLp 2, classicalPath T u 0⟫_ℂ =
      ∫ s in Ioc 0 t, ⟪φ.toLp 2, classicalPath T (tderiv T u) s⟫_ℂ := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hw := hu.tderiv hT
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsub' : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans hsub
  have hφ : MemLp φ 2 volume := φ.memLp 2 two_ne_zero
  set F : Plane → ℝ → ℂ := fun x s => conj (φ x) * tderiv T u (s, x) with hF
  have hFm : AEStronglyMeasurable (Function.uncurry F)
      ((volume : Measure Plane).prod (volume.restrict (Ioc 0 t))) := by
    have h1 : (volume : Measure Plane).prod (volume.restrict (Ioc 0 t)) =
        (volume.prod volume).restrict (univ ×ˢ Ioc 0 t) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h1]
    refine ContinuousOn.aestronglyMeasurable ?_ (MeasurableSet.univ.prod measurableSet_Ioc)
    refine ContinuousOn.mul ?_ ?_
    · exact (Complex.continuous_conj.comp (φ.continuous.comp continuous_fst)).continuousOn
    · exact hw.1.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp => ⟨hsub' hp.2, mem_univ _⟩
  have hFi : Integrable (Function.uncurry F)
      ((volume : Measure Plane).prod (volume.restrict (Ioc 0 t))) := by
    refine (integrable_prod_iff' hFm).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
      exact classical_integrable hφ (classicalPath_memLp hT hw (hsub' hs))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (classicalPath_continuousOn hT hw)
    refine Integrable.mono' (g := fun _ => ((∫ x, ‖φ x‖ ^ 2) + M ^ 2) / 2)
      (integrable_const _) hFm.norm.prod_swap.integral_prod_right' ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    have hs' := hsub' hs
    have hm := classicalPath_memLp hT hw hs'
    have iφ : Integrable (fun x => ‖φ x‖ ^ 2) volume := hφ.integrable_norm_pow two_ne_zero
    have iw : Integrable (fun x => ‖tderiv T u (s, x)‖ ^ 2) volume :=
      hm.integrable_norm_pow two_ne_zero
    have hW : ∫ x, ‖tderiv T u (s, x)‖ ^ 2 ≤ M ^ 2 := by
      have h1 : ∫ x, ‖tderiv T u (s, x)‖ ^ 2 = ‖classicalPath T (tderiv T u) s‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re]
        · refine integral_congr_ae ?_
          filter_upwards [classicalPath_coeFn hT hw hs'] with x hx
          rw [hx, inner_self_eq_norm_sq]
          rfl
        · exact L2.integrable_inner _ _
      rw [h1]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM s hs') 2
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    refine le_trans (integral_mono_of_nonneg (g := fun x => (‖φ x‖ ^ 2 +
      ‖tderiv T u (s, x)‖ ^ 2) / 2) (Eventually.of_forall fun x => norm_nonneg _)
      ((iφ.add iw).div_const 2) (Eventually.of_forall fun x => ?_)) ?_
    · change ‖conj (φ x) * tderiv T u (s, x)‖ ≤ (‖φ x‖ ^ 2 + ‖tderiv T u (s, x)‖ ^ 2) / 2
      rw [norm_mul, RCLike.norm_conj]
      nlinarith only [sq_nonneg (‖φ x‖ - ‖tderiv T u (s, x)‖)]
    · rw [integral_div, integral_add iφ iw]
      gcongr
  have hx : ∀ x, ∫ s in Ioc 0 t, F x s = conj (φ x) * u (t, x) - conj (φ x) * u (0, x) := by
    intro x
    have hc : ∀ g : HPlane → ℂ, HinfPath T g → ContinuousOn (fun s => g (s, x)) (Icc 0 T) :=
      fun g hg => hg.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => ⟨hs, mem_univ x⟩
    have hftc : ∫ s in (0 : ℝ)..t, tderiv T u (s, x) = u (t, x) - u (0, x) := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        (f := fun s => u (s, x)) ht.1 ((hc u hu).mono hsub) (fun s hs => ?_) ?_
      · have hs' : s ∈ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2 hs
        exact ((hu.hasDerivWithinAt_time hT (Ioo_subset_Icc_self hs') x).hasDerivAt
          (Icc_mem_nhds hs'.1 hs'.2)).hasDerivWithinAt
      · exact ((hc _ hw).mono (uIcc_subset_Icc h0 ht)).intervalIntegrable
    rw [intervalIntegral.integral_of_le ht.1] at hftc
    simp only [hF]
    rw [integral_const_mul, hftc, mul_sub]
  have iu : ∀ r ∈ Icc 0 T, Integrable (fun x => conj (φ x) * u (r, x)) volume :=
    fun r hr => classical_integrable hφ (classicalPath_memLp hT hu hr)
  rw [classical_inner hT hu ht, classical_inner hT hu h0, ← integral_sub (iu t ht) (iu 0 h0)]
  simp only [← hx]
  rw [integral_integral_swap hFi]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  exact (classical_inner hT hw (hsub' hs) φ).symm

/-- **Weak form of `(i∂_t + Δ) u = N`** for `u ∈ C^∞([0, T]; H^∞)`: for every Schwartz function `φ`
and `t ∈ [0, T]`, `⟨φ, u(t)⟩ = ⟨φ, u(0)⟩ + i (∫_0^t ⟨Δφ, u⟩ - ∫_0^t ⟨φ, N⟩)`. -/
theorem classical_weak (hT : 0 < T) (hu : HinfPath T u) (φ : 𝓢(Plane, ℂ)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ⟪φ.toLp 2, classicalPath T u t⟫_ℂ = ⟪φ.toLp 2, classicalPath T u 0⟫_ℂ +
      Complex.I * ((∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, classicalPath T u s⟫_ℂ) -
        ∫ s in Ioc 0 t, ⟪φ.toLp 2, classicalPath T (classicalSrc T u) s⟫_ℂ) := by
  have hsub' : Ioc 0 t ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
  have hi : ∀ (ψ : 𝓢(Plane, ℂ)) (g : HPlane → ℂ), HinfPath T g →
      IntegrableOn (fun s => ⟪ψ.toLp 2, classicalPath T g s⟫_ℂ) (Ioc 0 t) volume :=
    fun ψ g hg => ((classicalPath_integrable hT hg).const_inner _).integrableOn
  rw [← integral_sub (hi _ u hu) (hi φ _ (classicalSrc_hinfPath hT hu)), ← integral_const_mul,
    ← sub_eq_iff_eq_add', classical_ftc hT hu ht φ]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
    classical_inner_tderiv hT hu (hsub' hs) φ

end Magnetic
