module

public import css_gwp.Conclusion.Distributional.HeatDivPot.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.HelmholtzTransport.Basic

/-!
# Pairing `∫_s^S ∂^j e^{σΔ} f_j dσ` with test functions

Fubini's theorem, integration by parts in `x`, the derivative in `σ` of
`∫ e^{σΔ} u φ`, and its limit as `σ → 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open Magnetic.Heat

/-! ### Fubini -/

/-- If `∫_I ‖G σ‖₂ dσ < ∞` and `φ ∈ L²`, then `∫ (∫_I G dσ) φ dx = ∫_I ∫ G φ dx dσ`. -/
theorem integrable_and_integral_setIntegral_mul {I : Set ℝ} {G : ℝ → Plane → ℝ}
    (hGm : AEStronglyMeasurable (fun q : ℝ × Plane => G q.1 q.2)
      ((volume.restrict I).prod volume))
    (hfin : ∫⁻ σ in I, eLpNorm (G σ) 2 volume < ⊤) {φ : Plane → ℝ} (hφ : MemLp φ 2 volume) :
    Integrable (fun q : ℝ × Plane => G q.1 q.2 * φ q.2) ((volume.restrict I).prod volume) ∧
      ∫ x, (∫ σ in I, G σ x) * φ x = ∫ σ in I, ∫ x, G σ x * φ x := by
  have hm : AEStronglyMeasurable (fun q : ℝ × Plane => G q.1 q.2 * φ q.2)
      ((volume.restrict I).prod volume) := hGm.mul hφ.aestronglyMeasurable.comp_snd
  have hint : Integrable (fun q : ℝ × Plane => G q.1 q.2 * φ q.2)
      ((volume.restrict I).prod volume) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    have hle : ∀ᵐ σ ∂volume.restrict I,
        ∫⁻ x, ‖G σ x * φ x‖ₑ ≤ eLpNorm (G σ) 2 volume * eLpNorm φ 2 volume := by
      filter_upwards [hGm.prodMk_left] with σ hσ
      rw [← eLpNorm_one_eq_lintegral_eNorm (f := fun x => G σ x * φ x)
        (hσ.mul hφ.aestronglyMeasurable)]
      exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hσ hφ.aestronglyMeasurable
    refine (lintegral_mono_ae hle).trans_lt ?_
    rw [lintegral_mul_const' _ _ hφ.eLpNorm_ne_top]
    exact ENNReal.mul_lt_top hfin hφ.eLpNorm_lt_top
  refine ⟨hint, ?_⟩
  have h := integral_integral_swap (f := fun σ x => G σ x * φ x) hint
  rw [h]
  exact integral_congr_ae (Eventually.of_forall fun x => (integral_mul_const _ _).symm)

/-- `∫_s^S ‖divHeat f σ‖₂ dσ < ∞`. -/
theorem lintegral_eLpNorm_divHeat_lt_top {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {S s : ℝ} (hS : 0 < S) (hs : 0 ≤ s) :
    ∫⁻ σ in Ioc s S, eLpNorm (divHeat f σ) 2 volume < ⊤ := by
  obtain ⟨C, hC⟩ := eLpNorm_divHeat_le hS
  have hN : (∑ j, normSum 2 (6 / 5) (f j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => (hf j).ne
  have h1 : ∫⁻ σ in Ioc s S, eLpNorm (divHeat f σ) 2 volume ≤
      ∫⁻ σ in Ioc 0 S, C * (∑ j, normSum 2 (6 / 5) (f j)) *
        ENNReal.ofReal (σ ^ (-(5 / 6) : ℝ)) := by
    refine (lintegral_mono_set (Ioc_subset_Ioc hs le_rfl)).trans
      (setLIntegral_mono' measurableSet_Ioc fun σ hσ => (hC f hf σ hσ).trans_eq ?_)
    ring
  refine h1.trans_lt ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top hN),
    lintegral_rpow_neg_five_sixth le_rfl hS.le]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hN.lt_top)
    ENNReal.ofReal_lt_top

/-- `∫ heatDivPot S s f φ = ∫_s^S ∫ divHeat f σ φ` for `φ ∈ L²`. -/
theorem integral_heatDivPot_mul {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {S s : ℝ} (hS : 0 < S) (hs : 0 ≤ s) (hsS : s ≤ S)
    {φ : Plane → ℝ} (hφ : MemLp φ 2 volume) :
    ∫ x, heatDivPot S s f x * φ x = ∫ σ in s..S, ∫ x, divHeat f σ x * φ x := by
  rw [intervalIntegral.integral_of_le hsS]
  have h := (integrable_and_integral_setIntegral_mul (aestronglyMeasurable_divHeat_prod hf
    (I := Ioc s S) (fun σ hσ => hs.trans_lt hσ.1) measurableSet_Ioc)
    (lintegral_eLpNorm_divHeat_lt_top hf hS hs) hφ).2
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [heatDivPot_eq_setIntegral hf hs hsS])

/-- `σ ↦ ∫ divHeat f σ φ` is integrable on `(0, S)` for `φ ∈ L²`. -/
theorem intervalIntegrable_integral_divHeat {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {S : ℝ} (hS : 0 < S) {φ : Plane → ℝ}
    (hφ : MemLp φ 2 volume) :
    IntervalIntegrable (fun σ => ∫ x, divHeat f σ x * φ x) volume 0 S := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hS.le]
  exact (integrable_and_integral_setIntegral_mul (aestronglyMeasurable_divHeat_prod hf
    (I := Ioc 0 S) (fun σ hσ => hσ.1) measurableSet_Ioc)
    (lintegral_eLpNorm_divHeat_lt_top hf hS le_rfl) hφ).1.integral_prod_left

/-- `σ ↦ ∫ divHeat f σ φ` is continuous on `(0, ∞)` for a test function `φ`. -/
theorem continuousOn_integral_divHeat {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {φ : Plane → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    ContinuousOn (fun σ => ∫ x, divHeat f σ x * φ x) (Ioi 0) := by
  refine continuousOn_integral_of_compact_support hc.isCompact ?_ fun σ x _ hx => ?_
  · exact (continuousOn_divHeat hf).mul (hφ.comp continuous_snd).continuousOn
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-! ### Integration by parts -/

/-- A directional derivative of a smooth function is smooth. -/
theorem contDiff_dirDeriv {w : Plane → ℝ} (hw : ContDiff ℝ ∞ w) (v : Plane) :
    ContDiff ℝ ∞ fun x => fderiv ℝ w x v :=
  (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Integration by parts against a test function. -/
theorem integral_dirDeriv_mul {w φ : Plane → ℝ} (hw : ContDiff ℝ ∞ w) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : Plane) :
    ∫ x, fderiv ℝ w x v * φ x = -∫ x, w x * fderiv ℝ φ x v := by
  have h := HelmholtzTransport.integral_fderiv_mul_eq hφ hc hw v
  simp only [mul_comm (fderiv ℝ φ _ v), mul_comm (φ _)] at h
  rw [h, neg_neg]

/-- Directional derivatives of a smooth function commute. -/
theorem dirDeriv_comm {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (v w : Plane) (x : Plane) :
    fderiv ℝ (fun y => fderiv ℝ g y w) x v = fderiv ℝ (fun y => fderiv ℝ g y v) x w :=
  fderiv_apply_comm (hg.contDiffAt.of_le (by norm_cast)) v w

/-- The Laplacian of a smooth function is smooth. -/
theorem contDiff_planeLap {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (planeLap ψ) :=
  ContDiff.sum fun l _ => contDiff_dirDeriv (contDiff_dirDeriv hψ (e l)) (e l)

/-- The Laplacian of a compactly supported function is compactly supported. -/
theorem hasCompactSupport_planeLap {ψ : Plane → ℝ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (planeLap ψ) := by
  have h : ∀ l : Fin 2,
      HasCompactSupport fun x => fderiv ℝ (fun y => fderiv ℝ ψ y (e l)) x (e l) :=
    fun l => (hc.fderiv_apply (𝕜 := ℝ) (e l)).fderiv_apply (𝕜 := ℝ) (e l)
  have e1 : planeLap ψ = (fun x => fderiv ℝ (fun y => fderiv ℝ ψ y (e 0)) x (e 0)) +
      fun x => fderiv ℝ (fun y => fderiv ℝ ψ y (e 1)) x (e 1) := by
    funext x
    simp [planeLap, Fin.sum_univ_two]
  rw [e1]
  exact (h 0).add (h 1)

/-- `∫ Δw ∂_jψ = -∫ ∂_j w Δψ`. -/
theorem integral_lap_mul_dirDeriv {w ψ : Plane → ℝ} (hw : ContDiff ℝ ∞ w)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (j : Fin 2) :
    ∫ x, (∑ l, fderiv ℝ (fun y => fderiv ℝ w y (e l)) x (e l)) * fderiv ℝ ψ x (e j) =
      -∫ x, fderiv ℝ w x (e j) * planeLap ψ x := by
  set φ : Plane → ℝ := fun x => fderiv ℝ ψ x (e j) with hφdef
  have hφ : ContDiff ℝ ∞ φ := contDiff_dirDeriv hψ _
  have hφc : HasCompactSupport φ := hc.fderiv_apply (𝕜 := ℝ) _
  set χ : Fin 2 → Plane → ℝ := fun l x => fderiv ℝ (fun y => fderiv ℝ ψ y (e l)) x (e l)
    with hχdef
  have hχ : ∀ l, ContDiff ℝ ∞ (χ l) := fun l =>
    contDiff_dirDeriv (contDiff_dirDeriv hψ (e l)) (e l)
  have hχc : ∀ l, HasCompactSupport (χ l) := fun l =>
    (hc.fderiv_apply (𝕜 := ℝ) (e l)).fderiv_apply (𝕜 := ℝ) (e l)
  have comm : ∀ l x, fderiv ℝ (fun y => fderiv ℝ φ y (e l)) x (e l) =
      fderiv ℝ (χ l) x (e j) := by
    intro l x
    have h1 : (fun y => fderiv ℝ φ y (e l)) =
        fun y => fderiv ℝ (fun z => fderiv ℝ ψ z (e l)) y (e j) :=
      funext fun y => dirDeriv_comm hψ (e l) (e j) y
    rw [h1]
    exact dirDeriv_comm (contDiff_dirDeriv hψ (e l)) (e l) (e j) x
  have key : ∀ l, ∫ x, fderiv ℝ (fun y => fderiv ℝ w y (e l)) x (e l) * φ x =
      -∫ x, fderiv ℝ w x (e j) * χ l x := by
    intro l
    rw [integral_dirDeriv_mul (contDiff_dirDeriv hw (e l)) hφ hφc,
      integral_dirDeriv_mul hw (contDiff_dirDeriv hφ (e l))
        (hφc.fderiv_apply (𝕜 := ℝ) _), neg_neg,
      integral_dirDeriv_mul hw (hχ l) (hχc l), neg_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [comm])
  have i1 : ∀ l ∈ (Finset.univ : Finset (Fin 2)), Integrable
      (fun x => fderiv ℝ (fun y => fderiv ℝ w y (e l)) x (e l) * φ x) volume := fun l _ =>
    ((contDiff_dirDeriv (contDiff_dirDeriv hw (e l)) (e l)).continuous.mul
      hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have i2 : ∀ l ∈ (Finset.univ : Finset (Fin 2)), Integrable
      (fun x => fderiv ℝ w x (e j) * χ l x) volume := fun l _ =>
    ((contDiff_dirDeriv hw (e j)).continuous.mul
      (hχ l).continuous).integrable_of_hasCompactSupport (hχc l).mul_left
  have e2 : (fun x => fderiv ℝ w x (e j) * planeLap ψ x) =
      fun x => ∑ l, fderiv ℝ w x (e j) * χ l x := by
    funext x
    rw [planeLap, Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [e2, integral_finsetSum _ i1, integral_finsetSum _ i2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => key l

/-- `∫ divHeat f σ ψ = -∑ j, ∫ e^{σΔ} f_j ∂_jψ`. -/
theorem integral_divHeat_mul {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {σ : ℝ} (hσ : 0 < σ) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, divHeat f σ x * ψ x = -∑ j, ∫ x, heat σ (f j) x * fderiv ℝ ψ x (e j) := by
  have ha := fun j => heatAdm_of_normSum_lt_top (hf j)
  have i1 : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      Integrable (fun x => dheat j σ (f j) x * ψ x) volume := fun j _ =>
    ((continuous_dheat (ha j) j hσ).mul hψ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  simp only [divHeat, Finset.sum_mul]
  rw [integral_finsetSum _ i1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_dirDeriv_mul (contDiff_heat (ha j) hσ) hψ hc]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [fderiv_heat_apply (ha j) hσ])

/-! ### The derivative in `σ` -/

/-- `∂_σ ∫ e^{σΔ} u φ = ∫ (Δ e^{σΔ} u) φ` for a continuous compactly supported `φ`. -/
theorem hasDerivAt_integral_heat_mul {u φ : Plane → ℝ} (hu : HeatAdm u) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun s => ∫ x, heat s u x * φ x)
      (∫ x, (∑ l, fderiv ℝ (fun y => fderiv ℝ (heat σ u) y (e l)) x (e l)) * φ x) σ := by
  set D : ℝ → Plane → ℝ := fun s x => heatOp (kernDt 1) u s x with hD
  have hDc : ContinuousOn (fun q : ℝ × Plane => D q.1 q.2) (Ioi 0 ×ˢ univ) :=
    (contDiffOn_heatOp hu (kernDt 1)).continuousOn
  have hder : ∀ s, 0 < s → ∀ x, HasDerivAt (fun r => heat r u x) (D s x) s := by
    intro s hs x
    have h := ((hasFDerivAt_heatOp hu 1 (q := (s, x)) hs).comp s
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) s x)).hasDerivAt
    have h' : HasDerivAt (fun r => heatOp 1 u r x) (D s x) s := by
      refine h.congr_deriv ?_
      simp [hD]
    simpa only [heatOp_one] using h'
  have e1 : ∀ x, (∑ l, fderiv ℝ (fun y => fderiv ℝ (heat σ u) y (e l)) x (e l)) = D σ x :=
    fun x => (hasDerivAt_heat_time hu hσ x).unique (hder σ hσ x)
  simp only [e1]
  have hI : Icc (σ / 2) (2 * σ) ⊆ Ioi 0 := fun s hs => (half_pos hσ).trans_le hs.1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hc.isCompact).exists_bound_of_continuousOn
    (hDc.mono (prod_mono hI (subset_univ _)))
  have hmem : Icc (σ / 2) (2 * σ) ∈ 𝓝 σ := Icc_mem_nhds (by linarith) (by linarith)
  have hcont : ∀ s, 0 < s → Continuous fun x => heat s u x * φ x := fun s hs =>
    (continuous_heat hu hs).mul hφ
  have hDs : Continuous (D σ) := by
    have := hDc.comp_continuous (f := fun x : Plane => (σ, x)) (by fun_prop)
      fun x => ⟨hσ, mem_univ _⟩
    exact this
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => heat s u x * φ x) (F' := fun s x => D s x * φ x)
    (bound := fun x => M * ‖φ x‖) hmem ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hmem] with s hs
    exact (hcont s (hI hs)).aestronglyMeasurable
  · exact (hcont σ hσ).integrable_of_hasCompactSupport hc.mul_left
  · exact (hDs.mul hφ).aestronglyMeasurable
  · refine Eventually.of_forall fun x s hs => ?_
    by_cases hx : x ∈ tsupport φ
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM (s, x) ⟨hs, hx⟩) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · exact (hφ.norm.integrable_of_hasCompactSupport hc.norm).const_mul M
  · exact Eventually.of_forall fun x s hs => (hder s (hI hs) x).mul_const _

/-! ### The limit `σ → 0` -/

/-- The heat propagator is symmetric: `∫ (e^{sΔ} u) φ = ∫ u e^{sΔ} φ`. -/
theorem integral_heat_mul_comm {u φ : Plane → ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hu : MemLp u q volume) (hφ : Integrable φ volume) {s : ℝ} (hs : 0 < s) :
    ∫ x, heat s u x * φ x = ∫ y, u y * heat s φ y := by
  set Φ : Plane → Plane → ℝ := fun x y => heatKernel s (x - y) * u y * φ x with hΦ
  have hm : AEStronglyMeasurable (Function.uncurry Φ) (volume.prod volume) := by
    have h1 : Continuous fun q : Plane × Plane => heatKernel s (q.1 - q.2) :=
      (continuous_heatKernel s).comp (continuous_fst.sub continuous_snd)
    exact (h1.aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_snd).mul
      hφ.aestronglyMeasurable.comp_fst
  have hint : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    have hle : ∀ x, ∫⁻ y, ‖Φ x y‖ₑ ≤
        ENNReal.ofReal (s ^ (-(q⁻¹).toReal)) * eLpNorm u q volume * ‖φ x‖ₑ := by
      intro x
      have e1 : ∫⁻ y, ‖Φ x y‖ₑ = heatL s (fun y => ‖u y‖ₑ) x * ‖φ x‖ₑ := by
        unfold heatL
        rw [← lintegral_mul_const' _ _ eNorm_ne_top]
        refine lintegral_congr fun y => ?_
        rw [hΦ, eNorm_mul, eNorm_mul, Real.eNorm_of_nonneg (heatKernel_nonneg hs.le _)]
      rw [e1]
      exact mul_le_mul_left (heatL_enorm_le_eLpNorm hs hq hu.aestronglyMeasurable x) _
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top)]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top)
      hφ.hasFiniteIntegral
  have h := integral_integral_swap hint
  have e1 : ∀ x, heat s u x * φ x = ∫ y, Φ x y := by
    intro x
    simp only [heat, hΦ, smul_eq_mul]
    rw [integral_mul_const]
  have e2 : ∀ y, u y * heat s φ y = ∫ x, Φ x y := by
    intro y
    simp only [heat, hΦ, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : heatKernel s (y - x) = heatKernel s (x - y) := by
      simp only [heatKernel, norm_sub_rev]
    simp only [this]
    ring
  simp only [e1, e2]
  exact h

private lemma tendsto_eLpNorm_heat_sub_test {φ : Plane → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {p : ℝ≥0∞} (hp : p = 2 ∨ p = 6) :
    Tendsto (fun s => eLpNorm (fun x => heat s φ x - φ x) p volume) (𝓝[>] 0) (𝓝 0) := by
  have hφ2 : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport hc
  have h2 : Tendsto (fun s => eLpNorm (fun x => heat s φ x - φ x) 2 volume) (𝓝[>] 0) (𝓝 0) := by
    have hC : MemLp (fun x => (φ x : ℂ)) 2 volume := hφ2.ofReal
    refine (tendsto_eLpNorm_heat_sub hC).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have e1 : heat s (fun x => (φ x : ℂ)) - (fun x => (φ x : ℂ)) =
        fun x => (((heat s φ x - φ x : ℝ)) : ℂ) := by
      funext x
      have : heat s (fun x => (φ x : ℂ)) x = ((heat s φ x : ℝ) : ℂ) := by
        simp only [heat, Complex.real_smul, smul_eq_mul, ← Complex.ofReal_mul]
        exact integral_ofReal
      simp [this]
    have hm : AEStronglyMeasurable (fun x => heat s φ x - φ x) volume :=
      ((continuous_heat (heatAdm_of_memLp one_le_two hφ2) hs).sub hφ).aestronglyMeasurable
    rw [e1]
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hm
      (Eventually.of_forall fun x => Complex.norm_real _)
  rcases hp with rfl | rfl
  · exact h2
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsix : ∀ᶠ s in 𝓝[>] (0 : ℝ), eLpNorm (fun x => heat s φ x - φ x) 6 volume ^ (6 : ℝ) ≤
      ENNReal.ofReal (2 * M) ^ (4 : ℝ) *
        eLpNorm (fun x => heat s φ x - φ x) 2 volume ^ (2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hm : AEStronglyMeasurable (fun x => heat s φ x - φ x) volume :=
      ((continuous_heat (heatAdm_of_memLp one_le_two hφ2) hs).sub hφ).aestronglyMeasurable
    have hb : ∀ x, ‖heat s φ x - φ x‖ₑ ≤ ENNReal.ofReal (2 * M) := by
      intro x
      have hh : ‖heat s φ x‖ₑ ≤ ENNReal.ofReal M := by
        refine (enorm_heat_le s (le_of_lt hs) φ x).trans (heatL_le_of_ae_le hs
          (Eventually.of_forall fun y => ?_) x)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM y)
      refine eNorm_sub_le.trans ?_
      rw [two_mul, ENNReal.ofReal_add hM0 hM0, ← ofReal_norm (φ x)]
      exact add_le_add hh (ENNReal.ofReal_le_ofReal (hM x))
    have e6 : eLpNorm (fun x => heat s φ x - φ x) 6 volume ^ (6 : ℝ) =
        ∫⁻ x, ‖heat s φ x - φ x‖ₑ ^ (6 : ℝ) := by
      have := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 6) (by norm_num) hm
      simpa using this
    have e2 : eLpNorm (fun x => heat s φ x - φ x) 2 volume ^ (2 : ℝ) =
        ∫⁻ x, ‖heat s φ x - φ x‖ₑ ^ (2 : ℝ) := by
      have := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2) (by norm_num) hm
      simpa using this
    rw [e6, e2, ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun x => ?_
    rw [show (6 : ℝ) = 4 + 2 by norm_num,
      ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (hb x) (by norm_num)) _
  have h0 : Tendsto (fun s => ENNReal.ofReal (2 * M) ^ (4 : ℝ) *
      eLpNorm (fun x => heat s φ x - φ x) 2 volume ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (h2.ennrpow_const (2 : ℝ))
      (a := ENNReal.ofReal (2 * M) ^ (4 : ℝ))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
    simpa using this
  have h6 := (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) hsix).ennrpow_const (6 : ℝ)⁻¹
  simpa only [ENNReal.rpow_rpow_inv (by norm_num : (6 : ℝ) ≠ 0),
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 6⁻¹)] using h6

private lemma tendsto_integral_heat_mul_of_memLp {u φ : Plane → ℝ} {q p : ℝ≥0∞} (hq : 1 ≤ q)
    [ENNReal.HolderConjugate p q] (hp : p = 2 ∨ p = 6) (hu : MemLp u q volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun s => ∫ x, heat s u x * φ x) (𝓝[>] 0) (𝓝 (∫ x, u x * φ x)) := by
  have hφp : MemLp φ p volume := hφ.memLp_of_hasCompactSupport hc
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have h1 : Tendsto (fun s => eLpNorm (fun x => u x * heat s φ x - u x * φ x) 1 volume)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s => eLpNorm u q volume *
        eLpNorm (fun x => heat s φ x - φ x) p volume) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_heat_sub_test hφ hc hp)
        (a := eLpNorm u q volume) (Or.inr hu.eLpNorm_ne_top)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hm : AEStronglyMeasurable (fun x => heat s φ x - φ x) volume :=
      ((continuous_heat (heatAdm_of_memLp hp1 hφp) hs).sub hφ).aestronglyMeasurable
    have e1 : (fun x => u x * heat s φ x - u x * φ x) =
        fun x => u x * (heat s φ x - φ x) := funext fun x => (mul_sub _ _ _).symm
    rw [e1]
    exact eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p) (r := 1) hu.aestronglyMeasurable hm
  have hint : ∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (fun x => u x * heat s φ x) volume := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hu.integrable_mul (q := p) (memLp_heat hs hp1 le_rfl hφp)
  have hint0 : Integrable (fun x => u x * φ x) volume := hu.integrable_mul (q := p) hφp
  have h2 := tendsto_integral_of_L1' (fun x => u x * φ x) hint h1
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (integral_heat_mul_comm hq hu
    (hφ.integrable_of_hasCompactSupport hc) hs).symm

/-- `∫ e^{sΔ} u φ → ∫ u φ` as `s → 0⁺`, for `u ∈ L² + L^{6/5}` and `φ` a test function. -/
theorem tendsto_integral_heat_mul {u φ : Plane → ℝ} (hu : normSum 2 (6 / 5) u < ⊤)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun s => ∫ x, heat s u x * φ x) (𝓝[>] 0) (𝓝 (∫ x, u x * φ x)) := by
  obtain ⟨g, hg, hh⟩ := exists_split_of_normSum_lt_top hu
  set h : Plane → ℝ := fun x => u x - g x with hhdef
  have h22 : ENNReal.HolderConjugate 2 2 := inferInstance
  have h66 : ENNReal.HolderConjugate 6 (6 / 5) := by
    have r : Real.HolderConjugate 6 (6 / 5) :=
      Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
    have := r.ennrealOfReal
    rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat] at this
  have t1 := tendsto_integral_heat_mul_of_memLp (p := 2) one_le_two (Or.inl rfl) hg hφ hc
  have t2 := tendsto_integral_heat_mul_of_memLp (p := 6) one_le_six_div_five (Or.inr rfl) hh
    hφ hc
  have ag := heatAdm_of_memLp one_le_two hg
  have ah := heatAdm_of_memLp one_le_six_div_five hh
  have eu : u = g + h := by
    funext x
    simp [hhdef]
  have i : ∀ v : Plane → ℝ, Continuous v → Integrable (fun x => v x * φ x) volume :=
    fun v hv => (hv.mul hφ).integrable_of_hasCompactSupport hc.mul_left
  have e0 : ∫ x, u x * φ x = (∫ x, g x * φ x) + ∫ x, h x * φ x := by
    have i1 : Integrable (fun x => g x * φ x) volume :=
      hg.integrable_mul (q := 2) (hφ.memLp_of_hasCompactSupport hc)
    have i2 : Integrable (fun x => h x * φ x) volume :=
      hh.integrable_mul (q := 6) (hφ.memLp_of_hasCompactSupport hc)
    rw [← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hhdef]; ring)
  rw [e0]
  refine (t1.add t2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← integral_add (i _ (continuous_heat ag hs)) (i _ (continuous_heat ah hs))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [eu, heat_add ag ah hs, add_mul]

end Magnetic
