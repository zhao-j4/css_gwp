module

public import css_gwp.Caloric.MetricDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Evolution
import css_gwp.Caloric.Energy
import css_gwp.Caloric.ScalarData
import css_gwp.Caloric.ScalarBounds.Charge
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Heat.Strichartz
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.MagneticFieldSmoothing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The caloric trace map: the estimates obtained by integrating in heat-time

`phi_trace` and `phi_diff`, together with the general tools (sums over words, Minkowski in
heat-time over slices, the Cauchy–Schwarz bounds in `dr/r`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Words -/

/-- A sum over words of length `n + 1`, split according to the first letter. -/
theorem sum_word_cons {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List (Fin 2) → M) :
    ∑ J : Fin (n + 1) → Fin 2, f (List.ofFn J) =
      ∑ a, ∑ J : Fin n → Fin 2, f (a :: List.ofFn J) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Fin 2)
    (fun p => f (p.1 :: List.ofFn p.2)) _ fun p => ?_).symm
  simp [Fin.consEquiv, List.ofFn_succ]

/-- `jetDiff` of order one is the sum over the two directions. -/
theorem jetDiff_one (A A' : HConn) (p : ℝ≥0∞) (U U' : HPlane → ℂ) (s : ℝ) :
    jetDiff A A' 1 p U U' s = ∑ j, eLpNorm (fun x : Plane =>
      covD A (ex j) U (s, x) - covD A' (ex j) U' (s, x)) p volume := by
  unfold jetDiff
  rw [sum_word_cons 0 (fun L => eLpNorm (fun x : Plane =>
    iterCovD A ex L U (s, x) - iterCovD A' ex L U' (s, x)) p volume)]
  simp [iterCovD]

/-! ### Minkowski in heat-time -/

/-- Minkowski's inequality in heat-time: a function on the plane which is pointwise bounded by the
heat-time integral of `‖W‖` has its `L²` norm bounded by the integral of the `L²` norms. -/
theorem eLpNorm_two_le_lintegral_slices {W : HPlane → ℂ} {T σ S : ℝ} (hW : ContinuousOn W (slab T))
    (hσ : 0 ≤ σ) (hST : S ≤ T) {g : Plane → ℂ} (hg : Continuous g)
    (h : ∀ x, ‖g x‖ₑ ≤ ∫⁻ r in Ioo σ S, ‖W (r, x)‖ₑ) :
    eLpNorm g 2 volume ≤ ∫⁻ r in Ioo σ S, eLpNorm (fun x : Plane => W (r, x)) 2 volume := by
  have hsub : Ioo σ S ⊆ Ioo 0 T := Ioo_subset_Ioo hσ hST
  refine eLpNorm_two_le_of_forall_closedBall hg.aestronglyMeasurable fun n => ?_
  set K := Metric.closedBall (0 : Plane) n with hK
  have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_lt_top.ne
  have hmem : MemLp g 2 (volume.restrict K) :=
    memLp_restrict_of_continuous hg (isCompact_closedBall _ _)
  have hjoint : AEMeasurable (fun q : ℝ × Plane => ‖W (q.1, q.2)‖ₑ)
      ((volume.restrict (Ioo σ S)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hW.mono (prod_mono hsub (subset_univ K))).aestronglyMeasurable
      (measurableSet_Ioo.prod hKm)).eNorm
  refine (Heat.eLpNorm_le_lintegral_eLpNorm (ν := volume.restrict (Ioo σ S))
    (W := fun r x => W (r, x)) (by norm_num) ENNReal.ofNat_ne_top hmem hjoint ?_
    (Eventually.of_forall h)).trans (lintegral_mono fun r => ?_)
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_
    exact (continuous_slice_of_continuousOn_slab hW (hsub hr)).aestronglyMeasurable
  · exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-! ### Cauchy–Schwarz in `dr/r` -/

/-- `∫_I w g dr/r ≤ ‖w‖_{L²_{dr/r}} ‖g‖_{L²_{dr/r}}`. -/
theorem lintegral_mul_inv_le {I : Set ℝ} {w g F : ℝ → ℝ≥0∞} (hI : MeasurableSet I)
    (hw : AEMeasurable w (volume.restrict I)) (hg : AEMeasurable g (volume.restrict I))
    (h : ∀ r ∈ I, F r ≤ w r * g r * ENNReal.ofReal r⁻¹) :
    ∫⁻ r in I, F r ≤ scaleNorm I 2 w * scaleNorm I 2 g := by
  refine (setLIntegral_mono' hI h).trans ?_
  rw [← scaleNorm_one_eq (g := fun r => w r * g r) (hw.mul hg)]
  exact scaleNorm_one_mul_le hw hg

/-- `‖1‖_{L²_{dr/r}(σ, S)} = log^{1/2}(S/σ)`. -/
theorem scaleNorm_two_one {σ S : ℝ} (hσ : 0 < σ) (h : σ ≤ S) :
    scaleNorm (Ioo σ S) 2 (fun _ => 1) = ENNReal.ofReal (Real.log (S / σ) ^ (1 / 2 : ℝ)) := by
  have hS : 0 < S := hσ.trans_le h
  have h0 : ∀ r ∈ Ioo σ S, (0 : ℝ) ≤ r⁻¹ := fun r hr => (inv_pos.2 (hσ.trans hr.1)).le
  have hint : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo σ S) :=
    by
      have hc : ContinuousOn (fun r : ℝ => r⁻¹) (Icc σ S) :=
        continuousOn_id.inv₀ fun r hr => (hσ.trans_le hr.1).ne'
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlog : ∫⁻ r in Ioo σ S, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log (S / σ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo h0),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h,
      integral_inv_of_pos hσ hS]
  rw [scaleNorm_two_eq aemeasurable_const]
  simp only [one_pow, one_mul]
  rw [hlog, ENNReal.ofReal_rpow_of_nonneg (Real.log_nonneg ((one_le_div hσ).2 h)) (by norm_num)]

/-! ### Differences of covariant Laplacians -/

/-- `‖δ 𝐃^ℓ𝐃_ℓ U‖₂` is bounded by the sum over all words of length two. -/
theorem eLpNorm_covLap_sub_le (A A' : HConn) (U U' : HPlane → ℂ) (r : ℝ) :
    eLpNorm (fun x : Plane => covLap A ex U (r, x) - covLap A' ex U' (r, x)) 2 volume ≤
      ∑ J : Fin 2 → Fin 2, eLpNorm (fun x : Plane =>
        iterCovD A ex (List.ofFn J) U (r, x) - iterCovD A' ex (List.ofFn J) U' (r, x))
          2 volume := by
  rw [sum_word_cons 1 (fun L => eLpNorm (fun x : Plane =>
    iterCovD A ex L U (r, x) - iterCovD A' ex L U' (r, x)) 2 volume)]
  have he : (fun x : Plane => covLap A ex U (r, x) - covLap A' ex U' (r, x)) =
      ∑ j : Fin 2, fun x : Plane =>
        iterCovD A ex [j, j] U (r, x) - iterCovD A' ex [j, j] U' (r, x) := by
    funext x
    simp only [covLap, iterCovD, Finset.sum_apply, Finset.sum_sub_distrib]
  rw [he]
  refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [sum_word_cons 0 (fun L => eLpNorm (fun x : Plane =>
    iterCovD A ex (a :: L) U (r, x) - iterCovD A' ex (a :: L) U' (r, x)) 2 volume)]
  simp only [Finset.univ_unique, List.ofFn_zero, Finset.sum_const, Finset.card_singleton,
    one_smul]
  exact Finset.single_le_sum (f := fun b => eLpNorm (fun x : Plane =>
    iterCovD A ex [a, b] U (r, x) - iterCovD A' ex [a, b] U' (r, x)) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ a)

/-- The sum over `j` of `‖δ 𝐃^ℓ𝐃_ℓ 𝐃_j φ‖₂` is bounded by the sum over all words of length
three. -/
theorem sum_eLpNorm_covLap_covD_sub_le (A A' : HConn) (φ φ' : HPlane → ℂ) (r : ℝ) :
    ∑ j, eLpNorm (fun x : Plane => covLap A ex (covD A (ex j) φ) (r, x) -
        covLap A' ex (covD A' (ex j) φ') (r, x)) 2 volume ≤
      ∑ J : Fin 3 → Fin 2, eLpNorm (fun x : Plane =>
        iterCovD A ex (List.ofFn J) φ (r, x) - iterCovD A' ex (List.ofFn J) φ' (r, x))
          2 volume := by
  set N : List (Fin 2) → ℝ≥0∞ := fun L => eLpNorm (fun x : Plane =>
    iterCovD A ex L φ (r, x) - iterCovD A' ex L φ' (r, x)) 2 volume with hN
  have h1 : ∀ j : Fin 2, eLpNorm (fun x : Plane => covLap A ex (covD A (ex j) φ) (r, x) -
      covLap A' ex (covD A' (ex j) φ') (r, x)) 2 volume ≤ ∑ l : Fin 2, N [l, l, j] := by
    intro j
    have he : (fun x : Plane => covLap A ex (covD A (ex j) φ) (r, x) -
        covLap A' ex (covD A' (ex j) φ') (r, x)) =
        ∑ l : Fin 2, fun x : Plane =>
          iterCovD A ex [l, l, j] φ (r, x) - iterCovD A' ex [l, l, j] φ' (r, x) := by
      funext x
      simp only [covLap, iterCovD, Finset.sum_apply, Finset.sum_sub_distrib]
    rw [he]
    exact eLpNorm_sum_le (by norm_num)
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  change _ ≤ ∑ J : Fin 3 → Fin 2, N (List.ofFn J)
  have h3 : ∑ J : Fin 3 → Fin 2, N (List.ofFn J) = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      N [a, b, c] := by
    rw [sum_word_cons 2 N]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_word_cons 1 (fun L => N (a :: L))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sum_word_cons 0 (fun L => N (a :: b :: L))]
    simp
  rw [h3, Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  exact Finset.single_le_sum (f := fun b => ∑ c : Fin 2, N [l, b, c])
    (fun _ _ => zero_le) (Finset.mem_univ l)

/-- The heat-time integral over `[σ, S]` of a continuous function on the slab is continuous in the
space variable. -/
theorem continuous_intervalIntegral_slab {W : HPlane → ℂ} {T σ S : ℝ}
    (hW : ContinuousOn W (slab T)) (hσ : 0 < σ) (hσS : σ ≤ S) (hST : S < T) :
    Continuous fun x : Plane => ∫ r in σ..S, W (r, x) := by
  have hW' : Continuous fun q : Plane × Icc σ S => W ((q.2 : ℝ), q.1) :=
    hW.comp_continuous ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst)
      fun q => ⟨⟨hσ.trans_le q.2.2.1, q.2.2.2.trans_lt hST⟩, mem_univ _⟩
  have h1 : Continuous fun q : Plane × ℝ => W ((projIcc σ S hσS q.2 : ℝ), q.1) :=
    hW'.comp (continuous_fst.prodMk ((continuous_projIcc (h := hσS)).comp continuous_snd))
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : Plane) (r : ℝ) => W ((projIcc σ S hσS r : ℝ), x)) (μ := volume) h1 σ S
  refine h2.congr fun x => intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hσS] at hr
  simp only [projIcc_of_mem hσS hr]

/-! ### Scalar field -/

/-- `𝐃_v φ` is smooth on the slab, for a caloric flow. -/
theorem contDiffOn_covD_of_flow {T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (v : HPlane) : ContDiffOn ℝ ∞ (covD A v φ) (slab T) :=
  contDiffOn_covD (isOpen_slab T) h.ym.smooth h.smooth v

/-- The restriction of a continuous function on the slab to a line in heat-time. -/
theorem continuousOn_line_slab {T σ S : ℝ} {x : Plane} {W : HPlane → ℂ}
    (hW : ContinuousOn W (slab T)) (hσ : 0 < σ) (hσS : σ ≤ S) (hST : S < T) :
    ContinuousOn (fun r : ℝ => W (r, x)) (uIcc σ S) := by
  rw [uIcc_of_le hσS]
  exact hW.comp (Continuous.prodMk_left x).continuousOn fun r hr =>
    ⟨⟨hσ.trans_le hr.1, hr.2.trans_lt hST⟩, mem_univ _⟩

/-- `‖∫_σ^S f‖ ≤ ∫_σ^S ‖f‖`, as a lower integral. -/
theorem eNorm_intervalIntegral_le_lintegral {σ S : ℝ} (h : σ ≤ S) (f : ℝ → ℂ) :
    ‖∫ r in σ..S, f r‖ₑ ≤ ∫⁻ r in Ioo σ S, ‖f r‖ₑ := by
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]
  exact eNorm_integral_le_lintegral_eNorm _

/-- `‖δφ(σ) - δφ(S)‖₂ ≤ ∫_σ^S ‖δ𝐃^{(2)}φ(r)‖₂ dr`. -/
theorem eLpNorm_scalar_diff_le {S T σ : ℝ} (hT : S < T) {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ')
    (hσ : σ ∈ Ioc 0 S) :
    eLpNorm (fun x : Plane => (φ (σ, x) - φ' (σ, x)) - (φ (S, x) - φ' (S, x))) 2 volume ≤
      ∫⁻ r in Ioo σ S, ∑ J : Fin 2 → Fin 2, eLpNorm (fun x : Plane =>
        iterCovD A ex (List.ofFn J) φ (r, x) - iterCovD A' ex (List.ofFn J) φ' (r, x))
          2 volume := by
  set W : HPlane → ℂ := fun z => covLap A ex φ z - covLap A' ex φ' z with hWdef
  have hW : ContinuousOn W (slab T) :=
    ((contDiffOn_covLap (isOpen_slab T) h.ym.smooth h.smooth ex).continuousOn).sub
      (contDiffOn_covLap (isOpen_slab T) h'.ym.smooth h'.smooth ex).continuousOn
  have hσT : σ ∈ Ioo 0 T := ⟨hσ.1, hσ.2.trans_lt hT⟩
  have hST : S ∈ Ioo 0 T := ⟨hσ.1.trans_le hσ.2, hT⟩
  have hmemT : ∀ r ∈ uIcc σ S, r ∈ Ioo 0 T := fun r hr => by
    rw [uIcc_of_le hσ.2] at hr
    exact ⟨hσ.1.trans_le hr.1, hr.2.trans_lt hT⟩
  have hcont : ∀ t ∈ Ioo 0 T, Continuous fun x : Plane => φ (t, x) - φ' (t, x) := fun t ht =>
    (continuous_slice_of_continuousOn_slab h.smooth.continuousOn ht).sub
      (continuous_slice_of_continuousOn_slab h'.smooth.continuousOn ht)
  refine (eLpNorm_two_le_lintegral_slices hW hσ.1.le hT.le ((hcont σ hσT).sub (hcont S hST))
    fun x => ?_).trans (lintegral_mono fun r => eLpNorm_covLap_sub_le A A' φ φ' r)
  have hftc : ∫ r in σ..S, W (r, x) = (φ (S, x) - φ' (S, x)) - (φ (σ, x) - φ' (σ, x)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => φ (r, x) - φ' (r, x))
      (fun r hr => (h.hasDerivAt_scalar (hmemT r hr) x).sub (h'.hasDerivAt_scalar (hmemT r hr) x))
      (continuousOn_line_slab hW hσ.1 hσ.2 hT).intervalIntegrable
  have he : (φ (σ, x) - φ' (σ, x)) - (φ (S, x) - φ' (S, x)) = -∫ r in σ..S, W (r, x) := by
    rw [hftc, neg_sub]
  change ‖(φ (σ, x) - φ' (σ, x)) - (φ (S, x) - φ' (S, x))‖ₑ ≤ _
  rw [he, eNorm_neg]
  exact eNorm_intervalIntegral_le_lintegral hσ.2 _

/-- `normL2Linf` of `f` is at most `‖b‖_∞ + ‖f - b‖₂`. -/
theorem normL2Linf_le_add (f b : Plane → ℂ) :
    normL2Linf f ≤ eLpNorm b ⊤ volume + eLpNorm (fun x => f x - b x) 2 volume := by
  refine (iInf_le _ (fun x => f x - b x)).trans (le_of_eq ?_)
  have : (fun x => f x - (f x - b x)) = b := by
    funext x
    ring
  rw [this, add_comm]

/-- Scalar field difference at positive heat-times, with constant one. -/
theorem phi_diff {S T : ℝ} (hT : S < T) {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') {s : ℝ}
    (hs : s ∈ Ioc 0 S) :
    normL2Linf (fun x : Plane => φ (s, x) - φ' (s, x)) ≤
      eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume +
        ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)) *
          scaleNorm (Ioo s S) 2 (parNormDiff A A' 0 2 2 φ φ') := by
  refine (normL2Linf_le_add _ (fun x => φ (S, x) - φ' (S, x))).trans
    (add_le_add le_rfl ((eLpNorm_scalar_diff_le hT h h' hs).trans ?_))
  have hsub : Ioo s S ⊆ Ioo 0 T := Ioo_subset_Ioo hs.1.le hT.le
  have hN : AEMeasurable (parNormDiff A A' 0 2 2 φ φ') (volume.restrict (Ioo s S)) :=
    (aemeasurable_parNormDiff h.ym.smooth h'.ym.smooth h.smooth h'.smooth _ _ _).mono_set hsub
  rw [← scaleNorm_two_one hs.1 hs.2]
  refine lintegral_mul_inv_le measurableSet_Ioo aemeasurable_const hN fun r hr => le_of_eq ?_
  have hr0 : 0 < r := hs.1.trans hr.1
  have h1 : r ^ ((0 : ℝ) + ((2 : ℕ) : ℝ) / 2) = r := by norm_num
  unfold parNormDiff
  rw [h1, one_mul, mul_right_comm, ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne',
    ENNReal.ofReal_one, one_mul]

/-- Scalar field difference at `s = 0`, with constant one. -/
theorem phi_trace {S T : ℝ} (hS : 0 < S) (hT : S < T) {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') :
    normL2Linf (fun x => X.φ x - X'.φ x) ≤
      eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume +
        ENNReal.ofReal (S ^ (1 / 2 : ℝ)) *
          scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) 2 2 φ φ') := by
  refine (normL2Linf_le_add _ (fun x => φ (S, x) - φ' (S, x))).trans (add_le_add le_rfl ?_)
  set B := ENNReal.ofReal (S ^ (1 / 2 : ℝ)) *
    scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) 2 2 φ φ') with hB
  have hST : S ∈ Ioo 0 T := ⟨hS, hT⟩
  have hsub : Ioo 0 S ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hT.le
  have hN : AEMeasurable (parNormDiff A A' (-(1 / 2)) 2 2 φ φ') (volume.restrict (Ioo 0 S)) :=
    (aemeasurable_parNormDiff h.ym.smooth h'.ym.smooth h.smooth h'.smooth _ _ _).mono_set hsub
  -- the bound at positive heat-times
  have hpos : ∀ σ ∈ Ioo 0 S, eLpNorm (fun x : Plane =>
      (φ (σ, x) - φ' (σ, x)) - (φ (S, x) - φ' (S, x))) 2 volume ≤ B := by
    intro σ hσ
    refine (eLpNorm_scalar_diff_le hT h h' ⟨hσ.1, hσ.2.le⟩).trans ?_
    refine (lintegral_mono_set (Ioo_subset_Ioo hσ.1.le le_rfl)).trans ?_
    rw [hB, ← Real.sqrt_eq_rpow, ← scaleNorm_two_sqrt hS.le]
    refine lintegral_mul_inv_le measurableSet_Ioo (by fun_prop) hN fun r hr => le_of_eq ?_
    have hr0 : 0 < r := hr.1
    have h1 : r ^ (-(1 / 2) + ((2 : ℕ) : ℝ) / 2 : ℝ) = √r := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    unfold parNormDiff
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg r), Real.mul_self_sqrt hr0.le,
      mul_right_comm, ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one,
      one_mul]
  have hXm : AEStronglyMeasurable X.φ volume := by
    have := (X.weak_Dφ 0).2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at this
  have hX'm : AEStronglyMeasurable X'.φ volume := by
    have := (X'.weak_Dφ 0).2.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at this
  have hbm : Continuous fun x : Plane => φ (S, x) - φ' (S, x) :=
    (continuous_slice_of_continuousOn_slab h.smooth.continuousOn hST).sub
      (continuous_slice_of_continuousOn_slab h'.smooth.continuousOn hST)
  refine eLpNorm_two_le_of_forall_closedBall ((hXm.sub hX'm).sub hbm.aestronglyMeasurable)
    fun n => ?_
  set K := Metric.closedBall (0 : Plane) n with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hlim : Tendsto (fun σ => eLpNorm (fun x => φ (σ, x) - X.φ x) 2 (volume.restrict K) +
      eLpNorm (fun x => φ' (σ, x) - X'.φ x) 2 (volume.restrict K) + B) (𝓝[>] 0) (𝓝 B) := by
    have := ((h.trace_φ K hKc).add (h'.trace_φ K hKc)).add_const B
    simpa using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with σ hσ
  have hσT : σ ∈ Ioo 0 T := hsub hσ
  have h1 : AEStronglyMeasurable (fun x => φ (σ, x) - X.φ x) (volume.restrict K) :=
    (continuous_slice_of_continuousOn_slab h.smooth.continuousOn hσT).aestronglyMeasurable.sub
      hXm.restrict
  have h2 : AEStronglyMeasurable (fun x => φ' (σ, x) - X'.φ x) (volume.restrict K) :=
    (continuous_slice_of_continuousOn_slab h'.smooth.continuousOn hσT).aestronglyMeasurable.sub
      hX'm.restrict
  have he : (fun x => X.φ x - X'.φ x - (φ (S, x) - φ' (S, x))) =
      (((fun x => φ' (σ, x) - X'.φ x) - fun x => φ (σ, x) - X.φ x) +
        fun x => (φ (σ, x) - φ' (σ, x)) - (φ (S, x) - φ' (S, x))) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  change eLpNorm (fun x => X.φ x - X'.φ x - (φ (S, x) - φ' (S, x))) 2 (volume.restrict K) ≤ _
  rw [he]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · rw [add_comm]
    exact eLpNorm_sub_le one_le_two
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hpos σ hσ)

end Magnetic
