module

public import css_gwp.Magnetic.LinearDefs
import css_gwp.Magnetic.HelmholtzLp
import css_gwp.Magnetic.Helmholtz
import css_gwp.Magnetic.BiotSavart.Liouville
import css_gwp.Magnetic.BiotSavart.Convolution
import css_gwp.Magnetic.Analysis.WeakDeriv.Mollify
import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import css_gwp.Magnetic.Analysis.WeakPoincare

/-!
# The `L⁴` estimate for divergence free fields with curl in `L^{4/3}`

`‖W‖_{L⁴} ≤ C ‖curl W‖_{L^{4/3}}` for a weakly divergence free `W ∈ L⁴(ℝ²)`. Used in the proof of
Proposition B.4.
-/

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution

public section

namespace Magnetic

private lemma l4_holderTriple : ENNReal.HolderTriple 4 2 (4 / 3 : ℝ≥0∞) := by
  refine ⟨?_⟩
  have h : ((4 : ℝ≥0)⁻¹ + 2⁻¹ : ℝ≥0) = 3 / 4 := by
    rw [← NNReal.coe_inj]; push_cast; norm_num
  have h' := congrArg (fun a : ℝ≥0 => (a : ℝ≥0∞)) h
  rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  simpa [ENNReal.coe_inv, ENNReal.coe_div] using h'

/-- The derivative of a mollification falls on the mollifier. -/
private lemma l4_fderiv_moll (n : ℕ) {f : Plane → ℝ} (hf : LocallyIntegrable f) (v x : Plane) :
    fderiv ℝ (moll n f) x v = ∫ y, fderiv ℝ (mollifier n) (x - y) v * f y :=
  Poincare.fderiv_moll hf n x v

/-- The derivatives of a mollification of an `L⁴` function are in `L⁴`. -/
private lemma l4_memLp_fderiv_moll (n : ℕ) {f : Plane → ℝ} (hf : MemLp f 4 volume) (v : Plane) :
    MemLp (fun x => fderiv ℝ (moll n f) x v) 4 volume := by
  have hfl : LocallyIntegrable f := hf.locallyIntegrable (by norm_num)
  set k : Plane → ℝ := fun z => fderiv ℝ (mollifier n) z v with hk
  have hkc : Continuous k :=
    (((contDiff_mollifier (E := Plane) n).of_le (m :=
        1) (by exact_mod_cast le_top)).continuous_fderiv
      (by simp)).clm_apply continuous_const
  have hks : HasCompactSupport k := (hasCompactSupport_mollifier (E := Plane) n).fderiv_apply ℝ v
  have hK : ∫⁻ x, ‖k x‖ₑ ^ (1 : ℝ) ≠ ⊤ := by
    simp only [ENNReal.rpow_one]
    exact (hkc.integrable_of_hasCompactSupport (μ := volume) hks).hasFiniteIntegral.ne
  have hF : ∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ≠ ⊤ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 4) (by norm_num) (by norm_num)
      hf.aestronglyMeasurable).1 hf.eLpNorm_lt_top
    simpa using this.ne
  have hy := lintegral_young_ne_top (K := fun x => ‖k x‖ₑ) (F := fun x => ‖f x‖ₑ)
    hkc.measurable.eNorm hf.aestronglyMeasurable.eNorm (σ := 1) (r := 4) (m := 4) le_rfl
    (by norm_num) (by norm_num) (by norm_num) hK hF
  have hcont : Continuous fun x => fderiv ℝ (moll n f) x v :=
    ((contDiff_moll n hfl).of_le (m := 1) (by exact_mod_cast le_top)).continuous_fderiv
      (by simp) |>.clm_apply continuous_const
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 4) (by norm_num) (by norm_num)
    hcont.aestronglyMeasurable).2 (lt_of_le_of_lt (lintegral_mono fun x => ?_) hy.lt_top)
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [l4_fderiv_moll n hfl]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  exact lintegral_congr fun y => by rw [eNorm_mul]

/-- The `L²` norm of the gradient is invariant under dilations of `ℝ²`. -/
private lemma l4_eLpNorm_dilate {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fderiv ℝ fun x => χ (r⁻¹ • x)) 2 volume = eLpNorm (fderiv ℝ χ) 2 volume := by
  have hDχc : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have h1 : (fderiv ℝ fun x => χ (r⁻¹ • x)) = r⁻¹ • fun x => fderiv ℝ χ (r⁻¹ • x) := by
    funext x
    have h := ((hχ.differentiable (by simp)) (r⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r⁻¹)
    rw [show (fun x => χ (r⁻¹ • x)) = χ ∘ fun y => r⁻¹ • y from rfl]
    refine h.fderiv.trans ?_
    ext v
    simp
  have h2 : eLpNorm (fun x => fderiv ℝ χ (r⁻¹ • x)) 2 volume
      = ENNReal.ofReal r * eLpNorm (fderiv ℝ χ) 2 volume := by
    have hmap := Measure.map_addHaar_smul (volume : Measure Plane) (inv_ne_zero hr.ne')
    have h3 := eLpNorm_map_measure (μ := (volume : Measure Plane)) (p := 2)
      (g := fderiv ℝ χ) (f := fun x : Plane => r⁻¹ • x)
      (hDχc.aestronglyMeasurable) (measurable_const_smul _).aemeasurable
    refine h3.symm.trans ?_
    rw [hmap, eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) _ _
      hDχc.aestronglyMeasurable, smul_eq_mul, finrank_euclideanSpace_fin]
    congr 1
    have e : |((r⁻¹) ^ 2)⁻¹| = r ^ 2 := by
      rw [inv_pow, inv_inv, abs_of_nonneg (by positivity)]
    rw [e, ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h1]
  refine (eLpNorm_const_smul r⁻¹ (fun x => fderiv ℝ χ (r⁻¹ • x)) 2 volume).trans ?_
  rw [h2, ← mul_assoc, Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul]

/-- The gradient of a cutoff `ψ w`. -/
private lemma l4_cutoff_grad {ψ w : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hw : ContDiff ℝ ∞ w)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) {R : ℝ} (_hR : 0 < R)
    (hone : ∀ x ∈ ball (0 : Plane) R, ψ =ᶠ[𝓝 x] fun _ => 1) {N : ℝ≥0∞}
    (hN : eLpNorm (fderiv ℝ ψ) 2 volume = N) :
    eLpNorm (fderiv ℝ fun x => ψ x * w x) (4 / 3) volume ≤
      (∑ j, eLpNorm (fun x => fderiv ℝ w x (e j)) (4 / 3) volume) +
        eLpNorm ((ball (0 : Plane) R)ᶜ.indicator w) 4 volume * N := by
  have := l4_holderTriple
  have h1 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  set a : Plane → ℝ := fun x => ‖fderiv ℝ w x (e 0)‖ with ha
  set b : Plane → ℝ := fun x => ‖fderiv ℝ w x (e 1)‖ with hb
  set c : Plane → ℝ := fun x => (ball (0 : Plane) R)ᶜ.indicator w x * ‖fderiv ℝ ψ x‖ with hc
  have hDw : ∀ j, Continuous fun x => fderiv ℝ w x (e j) := fun j =>
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDψ : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hmain : eLpNorm (fderiv ℝ fun x => ψ x * w x) (4 / 3) volume ≤
      eLpNorm (fun x => (a x + b x) + ‖c x‖) (4 / 3) volume := by
    refine eLpNorm_mono_ae (((hψ.mul hw).continuous_fderiv (by simp)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (a x + b x) + ‖c x‖),
      fderiv_fun_mul (hψ.differentiable (by simp) x) (hw.differentiable (by simp) x)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have h01 : ‖fderiv ℝ w x‖ ≤ a x + b x := by
        refine (fderiv ℝ w x).opNorm_le_bound (by positivity) fun v => ?_
        have hv : v = v 0 • e 0 + v 1 • e 1 := by
          ext i
          fin_cases i <;> simp [e]
        have h0 : ∀ i, ‖v i‖ ≤ ‖v‖ := fun i => PiLp.norm_apply_le v i
        conv_lhs => rw [hv, map_add, map_smul, map_smul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, add_mul, mul_comm (a x), mul_comm (b x)]
        exact add_le_add (mul_le_mul_of_nonneg_right (h0 0) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (h0 1) (norm_nonneg _))
      rw [norm_smul]
      calc ‖ψ x‖ * ‖fderiv ℝ w x‖ ≤ 1 * ‖fderiv ℝ w x‖ :=
            mul_le_mul_of_nonneg_right (hψ1 x) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h01
    · rw [norm_smul]
      by_cases hx : x ∈ ball (0 : Plane) R
      · rw [(hone x hx).fderiv_eq]
        simp
      · simp only [hc, indicator_of_mem (mem_compl hx), norm_mul, norm_norm, le_refl]
  have ham : AEStronglyMeasurable a volume := (hDw 0).norm.aestronglyMeasurable
  have hbm : AEStronglyMeasurable b volume := (hDw 1).norm.aestronglyMeasurable
  have him : AEStronglyMeasurable ((ball (0 : Plane) R)ᶜ.indicator w) volume :=
    hw.continuous.aestronglyMeasurable.indicator measurableSet_ball.compl
  have hcm : AEStronglyMeasurable c volume := him.mul hDψ.norm.aestronglyMeasurable
  refine hmain.trans ((eLpNorm_add_le (f := fun x => a x + b x) (g := fun x => ‖c x‖) h1).trans
    (add_le_add ?_ ?_))
  · refine (eLpNorm_add_le (f := a) (g := b) h1).trans_eq ?_
    rw [Fin.sum_univ_two, ha, hb, eLpNorm_norm _ (hDw 0).aestronglyMeasurable,
      eLpNorm_norm _ (hDw 1).aestronglyMeasurable]
  · rw [eLpNorm_norm _ hcm, ← hN, ← eLpNorm_norm _ hDψ.aestronglyMeasurable]
    exact eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 2) (r := 4 / 3)
      (f := fun x => ‖fderiv ℝ ψ x‖) (φ := (ball (0 : Plane) R)ᶜ.indicator w)
      him hDψ.norm.aestronglyMeasurable

/-- Sobolev `W^{1,4/3}(ℝ²) ⊂ L⁴(ℝ²)` for smooth functions in `L⁴`. -/
private lemma l4_sobolev : ∃ S : ℝ≥0, ∀ w : Plane → ℝ, ContDiff ℝ ∞ w → MemLp w 4 volume →
    eLpNorm w 4 volume ≤ S * ∑ j, eLpNorm (fun x => fderiv ℝ w x (e j)) (4 / 3) volume := by
  set S := SNormLESNormFDerivOfEqConst ℝ (volume : Measure Plane) ((4 / 3 : ℝ≥0) : ℝ) with hS
  refine ⟨S, fun w hw hw4 => ?_⟩
  have := l4_holderTriple
  let χ : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ∞ (χ : Plane → ℝ) := χ.contDiff
  set R : ℕ → ℝ := fun m => m + 1 with hR
  have hR0 : ∀ m, 0 < R m := fun m => by positivity
  set ψ : ℕ → Plane → ℝ := fun m x => χ ((R m)⁻¹ • x) with hψ
  have hψs : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m => hχ.comp (contDiff_id.const_smul _)
  have hψc : ∀ m, HasCompactSupport (ψ m) := fun m =>
    χ.hasCompactSupport.comp_smul (inv_ne_zero (hR0 m).ne')
  -- the derivative of the cutoff
  have hDχc : Continuous (fderiv ℝ (χ : Plane → ℝ)) :=
    (χ.contDiff (n := 1)).continuous_fderiv (by simp)
  have hDχs : HasCompactSupport (fderiv ℝ (χ : Plane → ℝ)) := χ.hasCompactSupport.fderiv ℝ
  set N : ℝ≥0∞ := eLpNorm (fderiv ℝ (χ : Plane → ℝ)) 2 volume with hN
  have hNtop : N ≠ ⊤ := (hDχc.memLp_of_hasCompactSupport hDχs).eLpNorm_ne_top
  have hDψN : ∀ m, eLpNorm (fderiv ℝ (ψ m)) 2 volume = N := fun m =>
    l4_eLpNorm_dilate hχ (hR0 m)
  set D : ℝ≥0∞ := ∑ j, eLpNorm (fun x => fderiv ℝ w x (e j)) (4 / 3) volume with hD
  set T : ℕ → ℝ≥0∞ := fun m => eLpNorm ((ball (0 : Plane) (R m))ᶜ.indicator w) 4 volume with hT
  have hwc : Continuous w := hw.continuous
  have hDwc : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  have hDjc : ∀ j, Continuous fun x => fderiv ℝ w x (e j) := fun j =>
    hDwc.clm_apply continuous_const
  have hbound : ∀ m, eLpNorm (fun x => ψ m x * w x) 4 volume ≤ S * (D + T m * N) := by
    intro m
    have hu : ContDiff ℝ 1 (fun x => ψ m x * w x) :=
      ((hψs m).mul hw).of_le (by exact_mod_cast le_top)
    have h1 := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure Plane)) hu
      ((hψc m).mul_right) (p := 4 / 3) (p' := 4)
      (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
      (by rw [finrank_euclideanSpace_fin]; push_cast; norm_num)
    have e4 : ((4 / 3 : ℝ≥0) : ℝ≥0∞) = 4 / 3 := by
      rw [ENNReal.coe_div (by norm_num)]; rfl
    rw [e4] at h1
    refine h1.trans ?_
    refine mul_le_mul_right ?_ _
    exact l4_cutoff_grad (hψs m) hw (fun x => by
      rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one) (hR0 m) (fun x hx => by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      refine χ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hR0 m).le]
      rw [mem_ball_zero_iff] at hy
      exact (inv_mul_le_one₀ (hR0 m)).2 hy.le) (hDψN m)
  have hTlim : Tendsto T atTop (𝓝 0) := by
    have hrpow : ∀ m, T m = (∫⁻ x, ‖(ball (0 : Plane) (R m))ᶜ.indicator w x‖ₑ ^ (4 : ℝ))
        ^ (1 / 4 : ℝ) := fun m => by
      have := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := (volume : Measure Plane)) (p := 4)
        (by norm_num) (by norm_num)
        (hwc.aestronglyMeasurable.indicator (s := (ball (0 : Plane) (R m))ᶜ)
          measurableSet_ball.compl)
      simpa using this
    have hfin : ∫⁻ x, ‖w x‖ₑ ^ (4 : ℝ) ≠ ⊤ := by
      have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 4) (by norm_num) (by norm_num)
        hw4.aestronglyMeasurable).1 hw4.eLpNorm_lt_top
      simpa using this.ne
    have h0 : Tendsto (fun m => ∫⁻ x, ‖(ball (0 : Plane) (R m))ᶜ.indicator w x‖ₑ ^ (4 : ℝ))
        atTop (𝓝 (∫⁻ _ : Plane, (0 : ℝ≥0∞))) := by
      refine tendsto_lintegral_of_dominated_convergence (fun x => ‖w x‖ₑ ^ (4 : ℝ))
        (fun m => ((hwc.measurable.indicator measurableSet_ball.compl).eNorm).pow_const _)
        (fun m => Eventually.of_forall fun x => ?_) hfin (Eventually.of_forall fun x => ?_)
      · exact ENNReal.rpow_le_rpow (eNorm_indicator_le_eNorm_self _ _) (by norm_num)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with m hm
        have h1 : ‖x‖ < R m := by
          have h2 : (⌈‖x‖⌉₊ : ℝ) < m := by exact_mod_cast hm
          simp only [hR]
          linarith [Nat.le_ceil ‖x‖]
        rw [indicator_of_notMem (by simpa using h1)]
        simp
    rw [lintegral_zero] at h0
    have := h0.ennrpow_const (1 / 4 : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    exact this.congr fun m => (hrpow m).symm
  have hlim : Tendsto (fun m => (S : ℝ≥0∞) * (D + T m * N)) atTop (𝓝 (S * D)) := by
    have h1 : Tendsto (fun m => T m * N) atTop (𝓝 (0 * N)) :=
      ENNReal.Tendsto.mul_const hTlim (Or.inr hNtop)
    rw [zero_mul] at h1
    have h2 := h1.const_add D
    rw [add_zero] at h2
    exact ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.coe_ne_top)
  have hpt : ∀ᵐ x, Tendsto (fun m => ψ m x * w x) atTop (𝓝 (w x)) := by
    refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with m hm
    have h1 : ‖x‖ < R m := by
      have h2 : (⌈‖x‖⌉₊ : ℝ) < m := by exact_mod_cast hm
      simp only [hR]
      linarith [Nat.le_ceil ‖x‖]
    have h3 : ψ m x = 1 := by
      refine χ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hR0 m).le]
      exact (inv_mul_le_one₀ (hR0 m)).2 h1.le
    rw [h3, one_mul]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 4) (μ := (volume : Measure Plane))
    (fun m => ((hψs m).continuous.mul hwc).aestronglyMeasurable) w hwc.aestronglyMeasurable
        hpt).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall hbound)).trans_eq hlim.liminf_eq

/-- `‖W‖_{L⁴} ≤ C ‖curl W‖_{L^{4/3}}` for a weakly divergence free field `W ∈ L⁴(ℝ²)`. -/
theorem eLpNorm_four_le_curl_of_div_free : ∃ C : ℝ≥0, ∀ (W : Fin 2 → Plane → ℝ) (v : Plane → ℝ),
    (∀ k, MemLp (W k) 4 volume) → HasWeakDiv W 0 → HasWeakCurl W v → MemLp v (4 / 3) volume →
    ∀ k, eLpNorm (W k) 4 volume ≤ C * eLpNorm v (4 / 3) volume := by
  have h43 : (1 : ℝ≥0∞) < 4 / 3 := by
    rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]; norm_num
  have h43' : (4 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := exists_isHelmholtz h43 h43'
  obtain ⟨S, hS⟩ := l4_sobolev
  refine ⟨S * (2 * K), fun W v hW hdiv hcurl hv k => ?_⟩
  have hWl : ∀ k, LocallyIntegrable (W k) := fun k => (hW k).locallyIntegrable (by norm_num)
  have hvl : LocallyIntegrable v := hv.locallyIntegrable h43.le
  -- the estimate for the mollifications
  have key : ∀ n, eLpNorm (moll n (W k)) 4 volume ≤
      (S * (2 * K) : ℝ≥0) * eLpNorm v (4 / 3) volume := by
    intro n
    set w : Fin 2 → Plane → ℝ := fun k => moll n (W k) with hw
    set u : Plane → ℝ := moll n v with hu
    have hws : ∀ k, ContDiff ℝ ∞ (w k) := fun k => contDiff_moll n (hWl k)
    have hus : ContDiff ℝ ∞ u := contDiff_moll n hvl
    have hu43 : MemLp u (4 / 3) volume := memLp_moll h43.le h43' n hv
    have hw4 : ∀ k, MemLp (w k) 4 volume := fun k =>
      memLp_moll (by norm_num) (by norm_num) n (hW k)
    -- `div w = 0` and `curl w = u`
    have hdc : ∀ x, fderiv ℝ (w 0) x (e 0) + fderiv ℝ (w 1) x (e 1) = 0 ∧
        fderiv ℝ (w 1) x (e 0) - fderiv ℝ (w 0) x (e 1) = u x := by
      intro x
      set η : Plane → ℝ := fun y => mollifier n (x - y) with hη
      have hηs : ContDiff ℝ ∞ η := (contDiff_mollifier n).comp (contDiff_const.sub contDiff_id)
      have hηc : HasCompactSupport η :=
        (hasCompactSupport_mollifier (E := Plane) n).comp_homeomorph (Homeomorph.subLeft x)
      have hDη : ∀ y z, fderiv ℝ η y z = -fderiv ℝ (mollifier n) (x - y) z := by
        intro y z
        have h1 := (((contDiff_mollifier (E := Plane) n).differentiable (by simp))
          (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
        rw [show η = (mollifier n : Plane → ℝ) ∘ fun y => x - y from rfl]
        exact (congrArg (fun L : Plane →L[ℝ] ℝ => L z) h1.fderiv).trans (by simp)
      have hint : ∀ (i j : Fin 2), Integrable fun y => fderiv ℝ η y (e i) * W j y := fun i j =>
        integrable_dirD_mul hηs hηc (hWl j) _
      have hrep : ∀ (i j : Fin 2), fderiv ℝ (w j) x (e i) = -∫ y, fderiv ℝ η y (e i) * W j y := by
        intro i j
        rw [show w j = moll n (W j) from rfl, l4_fderiv_moll n (hWl j), ← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun y => by simp [hDη])
      constructor
      · have h1 := hdiv.2 η hηs hηc
        rw [integral_add (hint 0 0) (hint 1 1)] at h1
        simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] at h1
        rw [hrep, hrep]
        linarith
      · have h1 := hcurl.2 η hηs hηc
        rw [integral_sub (hint 0 1) (hint 1 0)] at h1
        have h2 : u x = ∫ y, η y * v y := by
          rw [hu, moll_apply]
          rfl
        rw [hrep, hrep, h2]
        linarith
    -- the derivatives of `w`
    have hD : ∀ j, ∑ k, eLpNorm (fun x => fderiv ℝ (w k) x (e j)) (4 / 3) volume ≤
        2 * (2 * K) * eLpNorm v (4 / 3) volume ∧
        ∀ k, eLpNorm (fun x => fderiv ℝ (w k) x (e j)) (4 / 3) volume ≤
          K * eLpNorm v (4 / 3) volume := by
      intro j
      set H : Fin 2 → Plane → ℝ :=
        ![fun x => if j = 0 then 0 else -u x, fun x => if j = 0 then u x else 0] with hH
      have hHm : ∀ i, MemLp (H i) (4 / 3) volume := by
        intro i
        fin_cases i <;> fin_cases j
        all_goals first
          | exact MemLp.zero
          | exact hu43.neg
          | exact hu43
      have hHsum : ∑ i, eLpNorm (H i) (4 / 3) volume ≤ eLpNorm v (4 / 3) volume := by
        refine le_trans ?_ (eLpNorm_moll_le h43.le h43' n hv)
        rw [Fin.sum_univ_two]
        fin_cases j
        · have h1 : H 0 = 0 := by funext x; simp [hH]
          have h2 : H 1 = u := by funext x; simp [hH]
          rw [h1, h2, eLpNorm_zero, zero_add]
        · have h1 : H 0 = -u := by funext x; simp [hH]
          have h2 : H 1 = 0 := by funext x; simp [hH]
          rw [h1, h2, eLpNorm_zero, add_zero, eLpNorm_neg]
      obtain ⟨B, C, hBC, hbd⟩ := hK H hHm
      set F : Fin 2 → Plane → ℝ := fun k x => fderiv ℝ (w k) x (e j) with hF
      have hFs : ∀ k, ContDiff ℝ ∞ (F k) := fun k => contDiff_dirD (hws k) _
      have hFm : ∀ k, MemLp (F k) 4 volume := fun k => l4_memLp_fderiv_moll n (hW k) _
      have hsymm : ∀ (f : Plane → ℝ), ContDiff ℝ ∞ f → ∀ a b x,
          fderiv ℝ (fun y => fderiv ℝ f y a) x b = fderiv ℝ (fun y => fderiv ℝ f y b) x a := by
        intro f hf a b x
        have h2 : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by exact WithTop.coe_le_coe.2 le_top)
        have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
          (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have h3 := h2.isSymmSndFDerivAt (by simp)
        rw [fderiv_clm_apply hd (differentiableAt_const a),
          fderiv_clm_apply hd (differentiableAt_const b)]
        simpa using h3.eq b a
      have hFdiv : ∀ x, fderiv ℝ (F 0) x (e 0) + fderiv ℝ (F 1) x (e 1) = 0 := by
        intro x
        simp only [hF]
        rw [hsymm _ (hws 0), hsymm _ (hws 1)]
        have h1 : (fun y => fderiv ℝ (w 0) y (e 0) + fderiv ℝ (w 1) y (e 1)) = fun _ => 0 :=
          funext fun y => (hdc y).1
        have h2 := congrArg (fun f : Plane → ℝ => fderiv ℝ f x (e j)) h1
        rw [fderiv_fun_add ((contDiff_dirD (hws 0) _).differentiable (by simp) x)
          ((contDiff_dirD (hws 1) _).differentiable (by simp) x)] at h2
        simpa using h2
      have hFcurl : ∀ x, fderiv ℝ (F 1) x (e 0) - fderiv ℝ (F 0) x (e 1) =
          fderiv ℝ u x (e j) := by
        intro x
        simp only [hF]
        rw [hsymm _ (hws 1), hsymm _ (hws 0)]
        have h1 : (fun y => fderiv ℝ (w 1) y (e 0) - fderiv ℝ (w 0) y (e 1)) = u :=
          funext fun y => (hdc y).2
        have h2 := congrArg (fun f : Plane → ℝ => fderiv ℝ f x (e j)) h1
        rw [fderiv_fun_sub ((contDiff_dirD (hws 1) _).differentiable (by simp) x)
          ((contDiff_dirD (hws 0) _).differentiable (by simp) x)] at h2
        simpa using h2
      -- integration by parts
      have hibp : ∀ (f ψ : Plane → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ∀ a, ∫ x, fderiv ℝ ψ x a * f x = -∫ x, ψ x * fderiv ℝ f x a := by
        intro f ψ hf hψ hc a
        have h := hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
          (hf.of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn a
        exact h.2.2 ψ hψ hc (subset_univ _)
      have hBl : ∀ i, LocallyIntegrable (B i) := fun i => (hBC.memLp_df i).locallyIntegrable h43.le
      have hCl : ∀ i, LocallyIntegrable (C i) := fun i => (hBC.memLp_cf i).locallyIntegrable h43.le
      have hFl : ∀ i, LocallyIntegrable (F i) := fun i => (hFs i).continuous.locallyIntegrable
      set Df : Fin 2 → Plane → ℝ := fun i x => F i x - B i x with hDf
      have hdivD : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ∫ x, (fderiv ℝ ψ x (e 0) * Df 0 x + fderiv ℝ ψ x (e 1) * Df 1 x) = 0 := by
        intro ψ hψ hc
        have iF : ∀ a i, Integrable fun x => fderiv ℝ ψ x a * F i x := fun a i =>
          integrable_dirD_mul hψ hc (hFl i) _
        have iB : ∀ a i, Integrable fun x => fderiv ℝ ψ x a * B i x := fun a i =>
          integrable_dirD_mul hψ hc (hBl i) _
        have e1 : (fun x => fderiv ℝ ψ x (e 0) * Df 0 x + fderiv ℝ ψ x (e 1) * Df 1 x) =
            fun x => (fderiv ℝ ψ x (e 0) * F 0 x + fderiv ℝ ψ x (e 1) * F 1 x) -
              (fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x) := by
          funext x; simp only [hDf]; ring
        have hF0 : ∫ x, (fderiv ℝ ψ x (e 0) * F 0 x + fderiv ℝ ψ x (e 1) * F 1 x) = 0 := by
          rw [integral_add (iF _ 0) (iF _ 1), hibp _ _ (hFs 0) hψ hc, hibp _ _ (hFs 1) hψ hc,
            ← neg_add, ← integral_add]
          · rw [neg_eq_zero]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
            simp only [Pi.zero_apply, ← mul_add, hFdiv, mul_zero]
          · exact (hψ.continuous.mul (contDiff_dirD (hFs 0)
              _).continuous).integrable_of_hasCompactSupport
              hc.mul_right
          · exact (hψ.continuous.mul (contDiff_dirD (hFs 1)
              _).continuous).integrable_of_hasCompactSupport
              hc.mul_right
        have i0 : Integrable fun x => fderiv ℝ ψ x (e 0) * F 0 x + fderiv ℝ ψ x (e 1) * F 1 x :=
          (iF _ 0).add (iF _ 1)
        have i1 : Integrable fun x => fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x :=
          (iB _ 0).add (iB _ 1)
        rw [e1, integral_sub i0 i1, hF0, hBC.div_free ψ hψ hc, sub_zero]
      have hcurlD : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ∫ x, (fderiv ℝ ψ x (e 0) * Df 1 x - fderiv ℝ ψ x (e 1) * Df 0 x) = 0 := by
        intro ψ hψ hc
        have iF : ∀ a i, Integrable fun x => fderiv ℝ ψ x a * F i x := fun a i =>
          integrable_dirD_mul hψ hc (hFl i) _
        have iB : ∀ a i, Integrable fun x => fderiv ℝ ψ x a * B i x := fun a i =>
          integrable_dirD_mul hψ hc (hBl i) _
        have iC : ∀ a i, Integrable fun x => fderiv ℝ ψ x a * C i x := fun a i =>
          integrable_dirD_mul hψ hc (hCl i) _
        have e1 : (fun x => fderiv ℝ ψ x (e 0) * Df 1 x - fderiv ℝ ψ x (e 1) * Df 0 x) =
            fun x => (fderiv ℝ ψ x (e 0) * F 1 x - fderiv ℝ ψ x (e 1) * F 0 x) -
              (fderiv ℝ ψ x (e 0) * B 1 x - fderiv ℝ ψ x (e 1) * B 0 x) := by
          funext x; simp only [hDf]; ring
        have hF0 : ∫ x, (fderiv ℝ ψ x (e 0) * F 1 x - fderiv ℝ ψ x (e 1) * F 0 x) =
            ∫ x, fderiv ℝ ψ x (e j) * u x := by
          rw [integral_sub (iF _ 1) (iF _ 0), hibp _ _ (hFs 1) hψ hc, hibp _ _ (hFs 0) hψ hc,
            hibp _ _ hus hψ hc, neg_sub_neg, ← integral_sub, ← integral_neg]
          · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            simp only [← hFcurl x]
            ring
          · exact (hψ.continuous.mul (contDiff_dirD (hFs 0)
              _).continuous).integrable_of_hasCompactSupport
              hc.mul_right
          · exact (hψ.continuous.mul (contDiff_dirD (hFs 1)
              _).continuous).integrable_of_hasCompactSupport
              hc.mul_right
        have hB0 : ∫ x, (fderiv ℝ ψ x (e 0) * B 1 x - fderiv ℝ ψ x (e 1) * B 0 x) =
            ∫ x, fderiv ℝ ψ x (e j) * u x := by
          have e2 : (fun x => fderiv ℝ ψ x (e 0) * H 1 x - fderiv ℝ ψ x (e 1) * H 0 x) =ᵐ[volume]
              fun x => (fderiv ℝ ψ x (e 0) * B 1 x - fderiv ℝ ψ x (e 1) * B 0 x) +
                (fderiv ℝ ψ x (e 0) * C 1 x - fderiv ℝ ψ x (e 1) * C 0 x) := by
            filter_upwards [hBC.add 0, hBC.add 1] with x h0 h1
            rw [h0, h1]; ring
          have i1 : Integrable fun x => fderiv ℝ ψ x (e 0) * B 1 x - fderiv ℝ ψ x (e 1) * B 0 x :=
            (iB _ 1).sub (iB _ 0)
          have i2 : Integrable fun x => fderiv ℝ ψ x (e 0) * C 1 x - fderiv ℝ ψ x (e 1) * C 0 x :=
            (iC _ 1).sub (iC _ 0)
          have h3 := integral_congr_ae e2
          rw [integral_add i1 i2, hBC.curl_free ψ hψ hc, add_zero] at h3
          rw [← h3]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          fin_cases j <;> simp [hH]
        have i0 : Integrable fun x => fderiv ℝ ψ x (e 0) * F 1 x - fderiv ℝ ψ x (e 1) * F 0 x :=
          (iF _ 1).sub (iF _ 0)
        have i1 : Integrable fun x => fderiv ℝ ψ x (e 0) * B 1 x - fderiv ℝ ψ x (e 1) * B 0 x :=
          (iB _ 1).sub (iB _ 0)
        rw [e1, integral_sub i0 i1, hF0, hB0, sub_self]
      have hFB : ∀ i, F i =ᵐ[volume] B i := by
        intro i
        have h0 : Df i =ᵐ[volume] 0 := by
          refine ae_eq_zero_of_weakly_harmonic_add (p₁ := 4) (p₂ := 4 / 3) (p₃ := 2)
            (by norm_num) (by norm_num) h43.le h43' (by norm_num) (by norm_num)
            (h₃ := 0) (hFm i) (hBC.memLp_df i).neg MemLp.zero
            (Eventually.of_forall fun x => by simp [hDf, sub_eq_add_neg]) fun ψ hψ hc => ?_
          exact integral_mul_lap_eq_zero_of_div_curl_free (B := Df)
            (fun k => (hFl k).sub (hBl k)) hdivD hcurlD i hψ hc
        filter_upwards [h0] with x hx
        exact sub_eq_zero.1 hx
      have hb : ∀ i, eLpNorm (F i) (4 / 3) volume ≤ K * eLpNorm v (4 / 3) volume := fun i => by
        rw [eLpNorm_congr_ae (hFB i)]
        exact (hbd i).1.trans (mul_le_mul_right hHsum _)
      refine ⟨?_, hb⟩
      refine (Finset.sum_le_sum fun i _ => hb i).trans ?_
      rw [Fin.sum_univ_two, ← two_mul, ← mul_assoc]
      exact mul_le_mul_left (mul_le_mul_right (le_mul_of_one_le_left zero_le one_le_two) _) _
    refine (hS (w k) (hws k) (hw4 k)).trans ?_
    have h2 : ∑ j, eLpNorm (fun x => fderiv ℝ (w k) x (e j)) (4 / 3) volume ≤
        (2 * K : ℝ≥0∞) * eLpNorm v (4 / 3) volume := by
      rw [Fin.sum_univ_two, two_mul, add_mul]
      exact add_le_add ((hD 0).2 k) ((hD 1).2 k)
    refine (mul_le_mul_right h2 _).trans_eq ?_
    push_cast
    ring
  have hlim := tendsto_eLpNorm_moll_sub (p := 4) (by norm_num) (by norm_num) (hW k)
  have hle : ∀ n, eLpNorm (W k) 4 volume ≤ eLpNorm (moll n (W k) - W k) 4 volume +
      (S * (2 * K) : ℝ≥0) * eLpNorm v (4 / 3) volume := by
    intro n
    have h1 := eLpNorm_sub_le (μ := (volume : Measure Plane)) (p := 4)
      (f := moll n (W k)) (g := moll n (W k) - W k) (by norm_num)
    rw [sub_sub_cancel] at h1
    rw [add_comm]
    exact h1.trans (add_le_add (key n) le_rfl)
  have h2 := hlim.add_const ((S * (2 * K) : ℝ≥0) * eLpNorm v (4 / 3) volume)
  rw [zero_add] at h2
  exact ge_of_tendsto h2 (Eventually.of_forall hle)

end Magnetic
