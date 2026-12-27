module

public import css_gwp.Magnetic.Analysis.WeakPartial
public import css_gwp.Magnetic.Heat.HeatOp
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify
import css_gwp.Magnetic.Analysis.SobolevH1
import css_gwp.Magnetic.Heat.HeatBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Sobolev inequalities on `ℝ²` for complex functions (auxiliary file for `SobolevScalar`)

For `u : ℝ² → ℂ` with weak derivatives `g_j = ∂_j u` (`HasWeakPartial`):

* `gn_complex`: `‖u‖_p ≤ C ‖u‖₂^{2/p} (∑_j ‖g_j‖₂)^{1-2/p}`, `2 ≤ p < ∞`;
* `sobolev_complex_W11`: `‖u‖₂ ≤ C ∑_j ‖g_j‖₁`, from the inequality for `C¹_c` functions in Mathlib,
  mollification, cutoff and Fatou's lemma;
* `sobolev_complex_Linfty`: `‖u‖_∞ ≤ C ‖u‖₄^{1/2} (∑_j ‖g_j‖₄)^{1/2}`, from
  `v(x) = e^{tΔ} v(x) - ∫₀^t ∑_j ∂_j e^{sΔ} ∂_j v(x) ds`, the `L⁴ → L^∞` heat kernel bounds,
  optimisation in `t`, and mollification.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open Magnetic.Heat

namespace Magnetic.SobolevScalar

/-! ### Gagliardo–Nirenberg -/

/-- **Gagliardo–Nirenberg inequality**, complex version: for `2 ≤ p < ∞` and `u ∈ H¹(ℝ²)` with
weak derivatives `g_j = ∂_j u`, `‖u‖_p ≤ C ‖u‖₂^{2/p} (∑_j ‖g_j‖₂)^{1-2/p}`. -/
theorem gn_complex {p : ℝ} (hp : 2 ≤ p) : ∃ C : ℝ≥0, ∀ (u : Plane → ℂ) (g : Fin 2 → Plane → ℂ),
    MemLp u 2 volume → (∀ j, HasWeakPartial j u (g j)) → (∀ j, MemLp (g j) 2 volume) →
      eLpNorm u (ENNReal.ofReal p) volume ≤
        C * eLpNorm u 2 volume ^ (2 / p) * (∑ j, eLpNorm (g j) 2 volume) ^ (1 - 2 / p) := by
  obtain ⟨C, hC⟩ := gagliardo_nirenberg_R2_H1 hp
  have hp0 : 0 < p := by linarith
  have hs : 0 ≤ 1 - 2 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp
  refine ⟨C.toNNReal, fun u g hu hw hg => ?_⟩
  obtain ⟨hm, hineq⟩ := hC u g hu hg hw
  have hγ : MemLp (fun x => ‖g 0 x‖ + ‖g 1 x‖) 2 volume := (hg 0).norm.add (hg 1).norm
  have hle : eLpNorm (fun x => ‖g 0 x‖ + ‖g 1 x‖) 2 volume ≤ ∑ j, eLpNorm (g j) 2 volume := by
    rw [Fin.sum_univ_two, ← eLpNorm_norm (g 0) (hg 0).aestronglyMeasurable,
      ← eLpNorm_norm (g 1) (hg 1).aestronglyMeasurable]
    exact eLpNorm_add_le (by norm_num)
  have h1 : eLpNorm u (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C.toNNReal *
      (eLpNorm u 2 volume).toReal ^ (2 / p) *
        (eLpNorm (fun x => ‖g 0 x‖ + ‖g 1 x‖) 2 volume).toReal ^ (1 - 2 / p)) := by
    rw [ENNReal.le_ofReal_iff_toReal_le hm.eLpNorm_lt_top.ne (by positivity)]
    refine hineq.trans ?_
    gcongr
    exact Real.le_coe_toNNReal C
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs,
    ENNReal.ofReal_toReal hu.eLpNorm_lt_top.ne, ENNReal.ofReal_toReal hγ.eLpNorm_lt_top.ne]
  gcongr

/-! ### `W^{1,1} ⊂ L²` -/

/-- The Gagliardo–Nirenberg–Sobolev inequality `W^{1,1}(ℝ²) ⊂ L²` for the cut-off `χ_n v` of a
smooth function `v`, with the error term produced by the cutoff. -/
theorem exists_cutoff_sobolev : ∃ K C : ℝ≥0, ∀ (v : Plane → ℂ) (n : ℕ), ContDiff ℝ ∞ v →
    eLpNorm (fun x => cutoffFn n x • v x) 2 volume ≤
      K * (∑ j, eLpNorm (fun x => fderiv ℝ v x (e j)) 1 volume +
        ENNReal.ofReal (C * (1 / ((n : ℝ) + 1))) * eLpNorm v 1 volume) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_cutoffFn_le
  lift C to ℝ≥0 using hC0
  have hfr : NNReal.HolderConjugate (Module.finrank ℝ Plane) 2 := by
    rw [finrank_euclideanSpace_fin, NNReal.holderConjugate_iff]
    exact ⟨by norm_num, by norm_num [← two_mul]⟩
  refine ⟨eLpNormLESNormFDerivOneConst (volume : Measure Plane) 2, 2 * C,
    fun v n hv => ?_⟩
  set w : Plane → ℂ := fun x => cutoffFn n x • v x with hw
  have hws : ContDiff ℝ ∞ w := (cutoffFn_contDiff n).smul hv
  have hwc : HasCompactSupport w := (cutoffFn_hasCompactSupport n).smul_right
  have hder : ∀ x j, ‖fderiv ℝ w x (e j)‖ ≤ ‖fderiv ℝ v x (e j)‖ + C / ((n : ℝ) + 1) * ‖v x‖ := by
    intro x j
    have h1 : HasFDerivAt w _ x :=
      (((cutoffFn_contDiff n).differentiable (by simp)) x).hasFDerivAt.smul
        ((hv.differentiable (by simp)) x).hasFDerivAt
    have h2 : fderiv ℝ w x (e j) =
        cutoffFn n x • fderiv ℝ v x (e j) + fderiv ℝ (cutoffFn n) x (e j) • v x := by
      rw [h1.fderiv]; simp
    have h3 : ‖fderiv ℝ (cutoffFn n) x (e j)‖ ≤ C / ((n : ℝ) + 1) :=
      ((fderiv ℝ (cutoffFn n) x).le_opNorm (e j)).trans (by simpa [norm_e_eq] using hC n x)
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    gcongr
    rw [Real.norm_of_nonneg (cutoffFn_nonneg n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoffFn_le_one n x)
  have hdm : ∀ j, AEStronglyMeasurable (fun x => fderiv ℝ v x (e j)) volume := fun j =>
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hbd : ∀ x, ‖fderiv ℝ w x‖ₑ ≤ (‖fderiv ℝ v x (e 0)‖ₑ + ‖fderiv ℝ v x (e 1)‖ₑ) +
      ENNReal.ofReal (2 * C * (1 / ((n : ℝ) + 1))) * ‖v x‖ₑ := by
    intro x
    have h1 : ‖fderiv ℝ w x‖ ≤ (‖fderiv ℝ v x (e 0)‖ + ‖fderiv ℝ v x (e 1)‖) +
        2 * C * (1 / ((n : ℝ) + 1)) * ‖v x‖ := by
      refine (norm_le_partials _).trans ((add_le_add (hder x 0) (hder x 1)).trans (le_of_eq ?_))
      ring
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  have hgns := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure Plane) (hws.of_le (by simp)) hwc hfr
  refine hgns.trans (mul_le_mul_right ?_ _)
  rw [eLpNorm_one_eq_lintegral_eNorm (hws.continuous_fderiv (by simp)).aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hv.continuous.aestronglyMeasurable, Fin.sum_univ_two,
    eLpNorm_one_eq_lintegral_eNorm (hdm 0), eLpNorm_one_eq_lintegral_eNorm (hdm 1),
    ← lintegral_const_mul'' _ hv.continuous.aestronglyMeasurable.eNorm,
    ← lintegral_add_left' (hdm 0).eNorm]
  refine (lintegral_mono hbd).trans (le_of_eq ?_)
  rw [NNReal.coe_mul, NNReal.coe_ofNat]
  exact lintegral_add_left' ((hdm 0).eNorm.add (hdm 1).eNorm) _

/-- **Sobolev inequality** `W^{1,1}(ℝ²) ⊂ L²(ℝ²)`, complex version. -/
theorem sobolev_complex_W11 : ∃ C : ℝ≥0, ∀ (u : Plane → ℂ) (g : Fin 2 → Plane → ℂ),
    Integrable u → (∀ j, HasWeakPartial j u (g j)) → (∀ j, Integrable (g j)) →
      eLpNorm u 2 volume ≤ C * ∑ j, eLpNorm (g j) 1 volume := by
  obtain ⟨K, C, hK⟩ := exists_cutoff_sobolev
  refine ⟨K, fun u g hu hw hg => ?_⟩
  have hu1 : MemLp u 1 volume := memLp_one_iff_integrable.2 hu
  have hg1 : ∀ j, MemLp (g j) 1 volume := fun j => memLp_one_iff_integrable.2 (hg j)
  have hY : ∀ n {f : Plane → ℂ}, MemLp f 1 volume →
      eLpNorm (mollify (molRho n) f) 1 volume ≤ eLpNorm f 1 volume := fun n f hf =>
    eLpNorm_mollify_le (molRho_contDiff n) (molRho_hasCompactSupport n) (molRho_nonneg n)
      (integral_molRho n) le_rfl ENNReal.one_ne_top hf
  have hvs : ∀ n, ContDiff ℝ ∞ (mollify (molRho n) u) := fun n =>
    mollify_contDiff (molRho_contDiff n) (molRho_hasCompactSupport n) hu.locallyIntegrable
  have hbd : ∀ n, eLpNorm (fun x => cutoffFn n x • mollify (molRho n) u x) 2 volume ≤
      K * (∑ j, eLpNorm (g j) 1 volume +
        ENNReal.ofReal (C * (1 / ((n : ℝ) + 1))) * eLpNorm u 1 volume) := fun n => by
    refine (hK _ n (hvs n)).trans ?_
    gcongr with j
    · have : (fun x => fderiv ℝ (mollify (molRho n) u) x (e j)) = mollify (molRho n) (g j) :=
        funext fun x => fderiv_mollify_apply_e (molRho_contDiff n) (molRho_hasCompactSupport n)
          (hw j) x
      rw [this]; exact hY n (hg1 j)
    · exact hY n hu1
  have hae : ∀ᵐ x, Tendsto (fun n => cutoffFn n x • mollify (molRho n) u x) atTop (𝓝 (u x)) := by
    filter_upwards [ae_tendsto_mollify hu.locallyIntegrable] with x hx
    refine hx.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
    have h1 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈‖x‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    rw [cutoffFn_eq_one (by linarith), one_smul]
  have hlim : Tendsto (fun n : ℕ => (K : ℝ≥0∞) * (∑ j, eLpNorm (g j) 1 volume +
      ENNReal.ofReal (C * (1 / ((n : ℝ) + 1))) * eLpNorm u 1 volume)) atTop
      (𝓝 (K * ∑ j, eLpNorm (g j) 1 volume)) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C : ℝ))
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hu1.eLpNorm_lt_top.ne)
    rw [zero_mul] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞))
      (h2.const_add (∑ j, eLpNorm (g j) 1 volume)) (Or.inr ENNReal.coe_ne_top)
    rwa [add_zero] at h3
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (((cutoffFn_contDiff n).smul
    (hvs n)).continuous.aestronglyMeasurable)) u hu.aestronglyMeasurable hae).trans ?_
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hbd)

/-! ### `W^{1,4} ⊂ L^∞` -/

/-- `e^{εΔ} v(x) → v(x)` as `ε → 0⁺` for every `x`, if `v` is continuous and bounded. -/
theorem tendsto_heat_zero {v : Plane → ℂ} (hv : Continuous v) {K : ℝ} (hK : ∀ x, ‖v x‖ ≤ K)
    (x : Plane) : Tendsto (fun ε => heat ε v x) (𝓝[>] 0) (𝓝 (v x)) := by
  have h1 : Tendsto (fun ε : ℝ => ∫ w, heatKernel 1 w • v (x - Real.sqrt ε • w)) (𝓝[>] 0)
      (𝓝 (∫ w, heatKernel 1 w • v x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => heatKernel 1 w * K)
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => Eventually.of_forall
        fun w => ?_) ((integrable_heatKernel one_pos).mul_const K)
      (Eventually.of_forall fun w => ?_)
    · exact ((continuous_heatKernel 1).smul (hv.comp (by fun_prop))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg zero_le_one w)]
      exact mul_le_mul_of_nonneg_left (hK _) (heatKernel_nonneg zero_le_one w)
    · have h2 : Continuous fun ε : ℝ => heatKernel 1 w • v (x - Real.sqrt ε • w) := by fun_prop
      have h3 := h2.tendsto 0
      simp only [Real.sqrt_zero, zero_smul, sub_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
  rw [integral_smul_const, integral_heatKernel one_pos, one_smul] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (heat_eq_integral_scaled v hε x).symm

/-- Time modulus of continuity of the heat flow of `v` with `∇v ∈ L⁴`:
`|e^{tΔ} v(x) - e^{εΔ} v(x)| ≤ 8 (t^{1/4} - ε^{1/4}) ∑_j ‖∂_j v‖₄`. -/
theorem norm_heat_sub_heat_le {v : Plane → ℂ} {g : Fin 2 → Plane → ℂ} (hv : HeatAdm v)
    (hw : ∀ j, HasWeakPartial j v (g j)) (hg : ∀ j, MemLp (g j) 4 volume) {ε t : ℝ} (hε : 0 < ε)
    (ht : ε ≤ t) (x : Plane) :
    ‖heat t v x - heat ε v x‖ ≤
      8 * (t ^ (1 / 4 : ℝ) - ε ^ (1 / 4 : ℝ)) * ∑ j, (eLpNorm (g j) 4 volume).toReal := by
  set G : ℝ := ∑ j, (eLpNorm (g j) 4 volume).toReal with hG
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hder : ∀ s, 0 < s → HasDerivAt (fun s => heat s v x - heat ε v x)
      (∑ j, fderiv ℝ (heat s (g j)) x (e j)) s := fun s hs => by
    have h1 := (hasDerivAt_heat_time hv hs x).sub_const (heat ε v x)
    have h2 : ∀ j, (fun y => fderiv ℝ (heat s v) y (e j)) = heat s (g j) := fun j =>
      funext fun y => fderiv_heat_of_hasWeakPartial hv (heatAdm_of_memLp h4 (hg j)) (hw j) hs y
    simpa only [h2] using h1
  have hB : ∀ s : ℝ, 0 < s → HasDerivAt (fun s : ℝ => 8 * (s ^ (1 / 4 : ℝ) - ε ^ (1 / 4 : ℝ)) * G)
      (2 * s ^ (-(3 / 4) : ℝ) * G) s := fun s hs => by
    have h1 := ((((Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl hs.ne')).sub_const
      (ε ^ (1 / 4 : ℝ))).const_mul 8).mul_const G)
    convert h1 using 1
    rw [show (1 / 4 - 1 : ℝ) = -(3 / 4) by norm_num]
    ring
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => heat s v x - heat ε v x) (a := ε) (b := t)
    (f' := fun s => ∑ j, fderiv ℝ (heat s (g j)) x (e j))
    (B := fun s => 8 * (s ^ (1 / 4 : ℝ) - ε ^ (1 / 4 : ℝ)) * G)
    (B' := fun s => 2 * s ^ (-(3 / 4) : ℝ) * G)
    (fun s hs => (hder s (hε.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (hder s (hε.trans_le hs.1)).hasDerivWithinAt) (by simp)
    (fun s hs => (hB s (hε.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (hB s (hε.trans_le hs.1)).hasDerivWithinAt) (fun s hs => ?_) ⟨ht, le_rfl⟩
  have hs0 : 0 < s := hε.trans_le hs.1
  refine (norm_sum_le _ _).trans ?_
  rw [hG, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (norm_fderiv_heat_le_of_memLp hs0 h4 (hg j) j x).trans (le_of_eq ?_)
  congr 3
  norm_num

/-- Pointwise bound for smooth bounded `v ∈ L⁴` with `∇v ∈ L⁴`:
`|v(x)| ≤ t^{-1/4} ‖v‖₄ + 8 t^{1/4} ∑_j ‖∂_j v‖₄` for all `t > 0`. -/
theorem norm_le_of_grad_L4 {v : Plane → ℂ} {g : Fin 2 → Plane → ℂ} (hvc : Continuous v)
    {K : ℝ} (hK : ∀ x, ‖v x‖ ≤ K) (hv : MemLp v 4 volume) (hw : ∀ j, HasWeakPartial j v (g j))
    (hg : ∀ j, MemLp (g j) 4 volume) {t : ℝ} (ht : 0 < t) (x : Plane) :
    ‖v x‖ ≤ t ^ (-(1 / 4) : ℝ) * (eLpNorm v 4 volume).toReal +
      8 * t ^ (1 / 4 : ℝ) * ∑ j, (eLpNorm (g j) 4 volume).toReal := by
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hG : 0 ≤ ∑ j, (eLpNorm (g j) 4 volume).toReal :=
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg
  refine le_of_tendsto (tendsto_heat_zero hvc hK x).norm ?_
  filter_upwards [Ioc_mem_nhdsGT ht] with ε hε
  have h1 := norm_heat_sub_heat_le (heatAdm_of_memLp h4 hv) hw hg hε.1 hε.2 x
  have h2 := norm_heat_le_of_memLp ht h4 hv x
  have h3 : ((4 : ℝ≥0∞)⁻¹).toReal = 1 / 4 := by norm_num
  rw [h3] at h2
  have h5 : ‖heat ε v x‖ ≤ ‖heat t v x‖ + ‖heat t v x - heat ε v x‖ := by
    have := norm_sub_le (heat t v x) (heat t v x - heat ε v x)
    rwa [sub_sub_cancel] at this
  refine h5.trans (add_le_add h2 (h1.trans ?_))
  gcongr
  exact sub_le_self _ (Real.rpow_nonneg hε.1.le _)

/-- Optimisation in the scale: `M ≤ t^{-1/4} A + 8 t^{1/4} G` for all `t > 0` gives
`M ≤ 9 A^{1/2} G^{1/2}`. -/
theorem le_of_forall_scale {M A G : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G)
    (h : ∀ t : ℝ, 0 < t → M ≤ t ^ (-(1 / 4) : ℝ) * A + 8 * t ^ (1 / 4 : ℝ) * G) :
    M ≤ 9 * A ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ) := by
  have key : ∀ η : ℝ, 0 < η → M ≤ 9 * (A + η) ^ (1 / 2 : ℝ) * (G + η) ^ (1 / 2 : ℝ) := by
    intro η hη
    set a := (A + η) ^ (1 / 2 : ℝ) with ha
    set b := (G + η) ^ (1 / 2 : ℝ) with hb
    have ha0 : 0 < a := Real.rpow_pos_of_pos (by linarith) _
    have hb0 : 0 < b := Real.rpow_pos_of_pos (by linarith) _
    have ha2 : A + η = a ^ 2 := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hb2 : G + η = b ^ 2 := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hq : 0 < a / b := div_pos ha0 hb0
    have h1 := h ((a / b) ^ (4 : ℝ)) (Real.rpow_pos_of_pos hq _)
    rw [← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, show (4 : ℝ) * -(1 / 4) = -1 by norm_num,
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_neg_one, Real.rpow_one, inv_div] at h1
    calc M ≤ b / a * A + 8 * (a / b) * G := h1
      _ ≤ b / a * a ^ 2 + 8 * (a / b) * b ^ 2 := by
          gcongr <;> linarith
      _ = 9 * a * b := by field_simp; ring
  have hlim : Tendsto (fun η : ℝ => 9 * (A + η) ^ (1 / 2 : ℝ) * (G + η) ^ (1 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (9 * A ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ))) := by
    have hc : Continuous fun η : ℝ => 9 * (A + η) ^ (1 / 2 : ℝ) * (G + η) ^ (1 / 2 : ℝ) := by
      have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      exact (continuous_const.mul ((continuous_const.add continuous_id).rpow_const
        fun _ => Or.inr h0)).mul ((continuous_const.add continuous_id).rpow_const
        fun _ => Or.inr h0)
    have := hc.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with η hη using key η hη)

/-- **Sobolev inequality** `‖u‖_∞ ≤ C ‖u‖₄^{1/2} (∑_j ‖∂_j u‖₄)^{1/2}` on `ℝ²`, complex version. -/
theorem sobolev_complex_Linfty : ∃ C : ℝ≥0, ∀ (u : Plane → ℂ) (g : Fin 2 → Plane → ℂ),
    MemLp u 4 volume → (∀ j, HasWeakPartial j u (g j)) → (∀ j, MemLp (g j) 4 volume) →
      eLpNorm u ⊤ volume ≤ C * eLpNorm u 4 volume ^ (1 / 2 : ℝ) *
        (∑ j, eLpNorm (g j) 4 volume) ^ (1 / 2 : ℝ) := by
  refine ⟨9, fun u g hu hw hg => ?_⟩
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have h4t : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  set A : ℝ := (eLpNorm u 4 volume).toReal with hA
  set G : ℝ := ∑ j, (eLpNorm (g j) 4 volume).toReal with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg
  have hY : ∀ n {f : Plane → ℂ}, MemLp f 4 volume →
      (eLpNorm (mollify (molRho n) f) 4 volume).toReal ≤ (eLpNorm f 4 volume).toReal :=
    fun n f hf => ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
      (eLpNorm_mollify_le (molRho_contDiff n) (molRho_hasCompactSupport n) (molRho_nonneg n)
        (integral_molRho n) h4 h4t hf)
  have hbd : ∀ n x, ∀ t : ℝ, 0 < t → ‖mollify (molRho n) u x‖ ≤
      t ^ (-(1 / 4) : ℝ) * A + 8 * t ^ (1 / 4 : ℝ) * G := fun n x t ht => by
    have hs := molRho_contDiff n
    have hc := molRho_hasCompactSupport n
    have hvs := mollify_contDiff hs hc (hu.locallyIntegrable h4)
    obtain ⟨K, hK⟩ := exists_norm_mollify_le hs hc (molRho_nonneg n) (integral_molRho n) h4 h4t hu
    have hm : ∀ {f : Plane → ℂ}, MemLp f 4 volume → MemLp (mollify (molRho n) f) 4 volume :=
      fun hf => memLp_mollify hs hc (molRho_nonneg n) (integral_molRho n) h4 h4t hf
    have hwn : ∀ j, HasWeakPartial j (mollify (molRho n) u) (mollify (molRho n) (g j)) := fun j =>
      hasWeakPartial_of_contDiff hvs fun x => fderiv_mollify_apply_e hs hc (hw j) x
    refine (norm_le_of_grad_L4 hvs.continuous hK (hm hu) hwn (fun j => hm (hg j)) ht x).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left (hY n hu) (by positivity))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hY n (hg j)) (by positivity))
  have hae : ∀ᵐ x, ‖u x‖ ≤ 9 * A ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_tendsto_mollify (hu.locallyIntegrable h4)] with x hx
    exact le_of_tendsto hx.norm (Eventually.of_forall fun n =>
      le_of_forall_scale ENNReal.toReal_nonneg hG0 (hbd n x))
  have h1 : eLpNorm u ⊤ volume ≤ ENNReal.ofReal (9 * A ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ)) := by
    simpa using eLpNorm_le_of_ae_bound (p := ⊤) hu.aestronglyMeasurable hae
  refine h1.trans (le_of_eq ?_)
  have hGe : ENNReal.ofReal G = ∑ j, eLpNorm (g j) 4 volume := by
    rw [hG, ENNReal.ofReal_sum_of_nonneg fun j _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_toReal (hg j).eLpNorm_lt_top.ne
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg hG0 (by norm_num), hGe,
    ENNReal.ofReal_toReal hu.eLpNorm_lt_top.ne]
  norm_num

end Magnetic.SobolevScalar
