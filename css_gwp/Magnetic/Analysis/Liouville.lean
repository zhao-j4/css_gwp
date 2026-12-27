module

public import css_gwp.Magnetic.Heat.HeatOp
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Liouville theorems for weakly harmonic functions on `ℝ²`

A function on `ℝ²` which is harmonic in the sense of distributions vanishes if either it is
continuous, bounded and tends to zero at infinity, or it belongs to `L^p`, `1 ≤ p < ∞`.
-/

public section

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ENNReal ContDiff Convolution Pointwise

namespace Magnetic

open Heat

private instance : (cocompact Plane).IsCountablyGenerated := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  infer_instance

/-! ### Harmonic functions with bounded derivatives -/

private lemma heatAdm_of_abs_le {f : Plane → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) : HeatAdm f :=
  heatAdm_of_bound hf.aestronglyMeasurable
    (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hM y))

/-- A smooth function with bounded derivatives up to order two, harmonic and vanishing at
infinity, is zero. -/
theorem eq_zero_of_smooth_harmonic {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) {M0 M1 M2 : ℝ}
    (h0 : ∀ x, |u x| ≤ M0) (h1 : ∀ x, ‖fderiv ℝ u x‖ ≤ M1)
    (h2 : ∀ (j : Fin 2) x, ‖fderiv ℝ (fun y => fderiv ℝ u y (e j)) x‖ ≤ M2)
    (hΔ : ∀ x, lap e u x = 0) (hinf : Tendsto u (cocompact Plane) (𝓝 0)) (x : Plane) :
    u x = 0 := by
  have hd : ∀ j : Fin 2, ContDiff ℝ ∞ (fun y => fderiv ℝ u y (e j)) := fun j =>
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdd : ∀ j : Fin 2,
      Continuous (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e j)) y (e j)) := fun j =>
    ((hd j).continuous_fderiv (by simp)).clm_apply continuous_const
  have huA : HeatAdm u := heatAdm_of_abs_le hu.continuous h0
  have he : ∀ j : Fin 2, ‖e j‖ = 1 := fun j => by simp [e]
  have hb1 : ∀ (j : Fin 2) y, ‖fderiv ℝ u y (e j)‖ ≤ M1 := fun j y =>
    ((fderiv ℝ u y).le_opNorm (e j)).trans (by simpa [he j] using h1 y)
  have hb2 : ∀ (j : Fin 2) y, |fderiv ℝ (fun z => fderiv ℝ u z (e j)) y (e j)| ≤ M2 := by
    intro j y
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (fun z => fderiv ℝ u z (e j)) y).le_opNorm (e j)).trans
      (by simpa [he j] using h2 j y)
  have hddA : ∀ j : Fin 2,
      HeatAdm (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e j)) y (e j)) := fun j =>
    heatAdm_of_abs_le (hdd j) (hb2 j)
  have hderiv : ∀ t, 0 < t → HasDerivAt (fun s => heat s u x) 0 t := by
    intro t ht
    refine (hasDerivAt_heat_time huA ht x).congr_deriv ?_
    have key : ∀ j : Fin 2, fderiv ℝ (fun y => fderiv ℝ (heat t u) y (e j)) x (e j)
        = heat t (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e j)) y (e j)) x := by
      intro j
      have e1 : (fun y => fderiv ℝ (heat t u) y (e j))
          = heat t (fun y => fderiv ℝ u y (e j)) := funext fun y =>
        fderiv_heat_of_contDiff (hu.of_le (by simp)) (K := M0) (K' := M1)
          (fun z => (Real.norm_eq_abs _).trans_le (h0 z)) h1 ht y j
      rw [e1]
      exact fderiv_heat_of_contDiff ((hd j).of_le (by simp)) (hb1 j) (h2 j) ht x j
    simp only [key, Fin.sum_univ_two]
    rw [← heat_add (hddA 0) (hddA 1) ht]
    have : ((fun y => fderiv ℝ (fun z => fderiv ℝ u z (e 0)) y (e 0))
        + fun y => fderiv ℝ (fun z => fderiv ℝ u z (e 1)) y (e 1)) = fun _ => 0 := by
      funext y
      simpa [lap, Fin.sum_univ_two] using hΔ y
    rw [this, heat_const 0 ht]
  have hconst : ∀ t, 0 < t → heat t u x = heat 1 u x := fun t ht =>
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hderiv s hs).deriv) ht one_pos
  have hG : Integrable (heatKernel 1) := integrable_heatKernel one_pos
  have hlim : ∀ (l : Filter ℝ) [l.IsCountablyGenerated] (v : Plane → ℝ),
      (∀ᶠ t in l, 0 < t) →
      (∀ᵐ w : Plane, Tendsto (fun t => u (x - Real.sqrt t • w)) l (𝓝 (v w))) →
      Tendsto (fun t => heat t u x) l (𝓝 (∫ w, heatKernel 1 w • v w)) := by
    intro l _ v hl hv
    have : Tendsto (fun t => ∫ w, heatKernel 1 w • u (x - Real.sqrt t • w)) l
        (𝓝 (∫ w, heatKernel 1 w • v w)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖heatKernel 1 w‖ * M0)
        (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t =>
          Eventually.of_forall fun w => ?_) (hG.norm.mul_const M0) ?_
      · exact hG.aestronglyMeasurable.smul
          (hu.continuous.comp (by fun_prop)).aestronglyMeasurable
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (h0 _)) (norm_nonneg _)
      · filter_upwards [hv] with w hw using hw.const_smul _
    refine this.congr' ?_
    filter_upwards [hl] with t ht using (heat_eq_integral_scaled u ht x).symm
  have hzero : Tendsto (fun t => heat t u x) (𝓝[>] 0) (𝓝 (∫ w, heatKernel 1 w • u x)) := by
    refine hlim _ (fun _ => u x) self_mem_nhdsWithin (Eventually.of_forall fun w => ?_)
    have : Continuous fun t => u (x - Real.sqrt t • w) := hu.continuous.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have htop : Tendsto (fun t => heat t u x) atTop (𝓝 (∫ w : Plane, heatKernel 1 w • (0 : ℝ))) := by
    refine hlim _ (fun _ => 0) (eventually_gt_atTop 0) ?_
    have h00 : ∀ᵐ w : Plane, w ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h00] with w hw
    refine hinf.comp ?_
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : Tendsto (fun t => Real.sqrt t * ‖w‖ - ‖x‖) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (Real.tendsto_sqrt_atTop.atTop_mul_const (norm_pos_iff.2 hw))
    refine tendsto_atTop_mono (fun t => ?_) this
    have := norm_sub_norm_le (Real.sqrt t • w) x
    rwa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t), norm_sub_rev] at this
  have e0 : heat 1 u x = 0 := by
    refine tendsto_nhds_unique ?_ (show Tendsto (fun t => heat t u x) atTop (𝓝 0) by
      simpa using htop)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht using (hconst t ht).symm
  have e1 : u x = heat 1 u x := by
    have hI : ∫ w : Plane, heatKernel 1 w = 1 := integral_heatKernel one_pos
    have h3 : Tendsto (fun t => heat t u x) (𝓝[>] 0) (𝓝 (u x)) := by
      simpa only [integral_smul_const, hI, one_smul] using hzero
    refine tendsto_nhds_unique h3 ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hconst t ht).symm
  rw [e1, e0]

/-! ### Mollification -/

/-- `∂_v (φ ⋆ h) = (∂_v φ) ⋆ h`. -/
lemma fderiv_conv_apply {φ h : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hh : LocallyIntegrable h volume) (x v : Plane) :
    fderiv ℝ (φ ⋆[mul ℝ ℝ, volume] h) x v
      = ((fun y => fderiv ℝ φ y v) ⋆[mul ℝ ℝ, volume] h) x := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  rw [(hc.hasFDerivAt_convolution_left (mul ℝ ℝ) h1 hh x).fderiv]
  have hex := (hc.fderiv ℝ).convolutionExists_left ((mul ℝ ℝ).precompL Plane)
    (h1.continuous_fderiv one_ne_zero) hh x
  rw [convolution_def, convolution_def, ContinuousLinearMap.integral_apply hex]
  rfl

/-- A convolution of a test function with a bounded function is bounded. -/
private lemma abs_conv_le {φ h : Plane → ℝ} (hφ : Integrable φ) {M : ℝ} (hM : ∀ y, |h y| ≤ M)
    (x : Plane) : |(φ ⋆[mul ℝ ℝ, volume] h) x| ≤ (∫ t, |φ t|) * M := by
  rw [convolution_def, ← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hφ.abs.mul_const M) (Eventually.of_forall fun t => ?_)
  rw [mul_apply', norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)

/-- A continuous, bounded, weakly harmonic function on `ℝ²` which vanishes at infinity is zero. -/
theorem eq_zero_of_weakly_harmonic_of_tendsto {h : Plane → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) (hinf : Tendsto h (cocompact Plane) (𝓝 0))
    (hΔ : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ x, h x * lap e ψ x = 0)
    (x : Plane) : h x = 0 := by
  have hl : LocallyIntegrable h volume := hh.locallyIntegrable
  have hmoll : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ z, (φ ⋆[mul ℝ ℝ, volume] h) z = 0 := by
    intro φ hφ hc z
    set u := φ ⋆[mul ℝ ℝ, volume] h with hu_def
    have hφd : ∀ (ψ : Plane → ℝ), ContDiff ℝ ∞ ψ → ∀ v : Plane,
        ContDiff ℝ ∞ (fun y => fderiv ℝ ψ y v) := fun ψ hψ v =>
      (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hu : ContDiff ℝ ∞ u := hc.contDiff_convolution_left (mul ℝ ℝ) hφ hl
    have hd1 : ∀ v : Plane, (fun y => fderiv ℝ u y v)
        = (fun y => fderiv ℝ φ y v) ⋆[mul ℝ ℝ, volume] h := fun v =>
      funext fun y => fderiv_conv_apply hφ hc hl y v
    have hd2 : ∀ v w y, fderiv ℝ (fun y => fderiv ℝ u y v) y w
        = ((fun a => fderiv ℝ (fun b => fderiv ℝ φ b v) a w) ⋆[mul ℝ ℝ, volume] h) y := by
      intro v w y
      rw [hd1 v]
      exact fderiv_conv_apply (hφd φ hφ v) (hc.fderiv_apply ℝ v) hl y w
    have hint : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Integrable ψ :=
      fun ψ hψ hψc => hψ.continuous.integrable_of_hasCompactSupport hψc
    have hbdd : ∀ (ψ : Plane → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∀ y, |(ψ ⋆[mul ℝ ℝ, volume] h) y| ≤ (∫ t, |ψ t|) * M := fun ψ hψ hψc y =>
      abs_conv_le (hint ψ hψ hψc) hM y
    have hbv : ∀ (w : Plane → (Plane →L[ℝ] ℝ)) (A : Fin 2 → ℝ), (∀ y j, |w y (e j)| ≤ A j) →
        ∀ y, ‖w y‖ ≤ ∑ j, A j := by
      intro w A hw y
      have hA : ∀ j, 0 ≤ A j := fun j => (abs_nonneg _).trans (hw y j)
      refine opNorm_le_bound _ (Finset.sum_nonneg fun j _ => hA j) fun v => ?_
      have hv : v = v 0 • e 0 + v 1 • e 1 := by
        ext i; fin_cases i <;> simp [e]
      have hvi : ∀ i : Fin 2, ‖v i‖ ≤ ‖v‖ := fun i => PiLp.norm_apply_le v i
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, Fin.sum_univ_two, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_smul, mul_comm] <;>
        exact mul_le_mul (by rw [Real.norm_eq_abs]; exact hw y _) (hvi _) (norm_nonneg _) (hA _)
    refine eq_zero_of_smooth_harmonic hu (M0 := (∫ t, |φ t|) * M)
      (M1 := ∑ j : Fin 2, (∫ t, |fderiv ℝ φ t (e j)|) * M)
      (M2 := ∑ i : Fin 2, ∑ j : Fin 2,
        (∫ t, |fderiv ℝ (fun b => fderiv ℝ φ b (e i)) t (e j)|) * M)
      (hbdd φ hφ hc) ?_ ?_ ?_ ?_ z
    · refine hbv _ _ fun y j => ?_
      rw [show fderiv ℝ u y (e j) = _ from congrFun (hd1 (e j)) y]
      exact hbdd _ (hφd φ hφ _) (hc.fderiv_apply ℝ _) y
    · intro i y
      have hb : ∀ y j, |fderiv ℝ (fun y => fderiv ℝ u y (e i)) y (e j)|
          ≤ (∫ t, |fderiv ℝ (fun b => fderiv ℝ φ b (e i)) t (e j)|) * M := by
        intro y j
        rw [hd2]
        exact hbdd _ (hφd _ (hφd φ hφ _) _)
          ((hc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e j)) y
      refine (hbv _ _ hb y).trans ?_
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      exact Finset.single_le_sum (f := fun i : Fin 2 => ∑ j : Fin 2,
        (∫ t, |fderiv ℝ (fun b => fderiv ℝ φ b (e i)) t (e j)|) * M)
        (fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (integral_nonneg fun t => abs_nonneg _) hM0) (Finset.mem_univ i)
    · intro y
      have hc2 : ∀ j : Fin 2, HasCompactSupport
          (fun a => fderiv ℝ (fun b => fderiv ℝ φ b (e j)) a (e j)) := fun j =>
        (hc.fderiv_apply ℝ (e j)).fderiv_apply ℝ (e j)
      have hex : ∀ j : Fin 2, Integrable (fun t =>
          h t * fderiv ℝ (fun b => fderiv ℝ φ b (e j)) (y - t) (e j)) := by
        intro j
        have hcont := (hφd _ (hφd φ hφ (e j)) (e j)).continuous
        exact (hh.mul (hcont.comp (continuous_sub_left y))).integrable_of_hasCompactSupport
          (((hc2 j).comp_homeomorph (Homeomorph.subLeft y)).mul_left)
      have hψ : ContDiff ℝ ∞ (fun t => φ (y - t)) := hφ.comp (contDiff_const.sub contDiff_id)
      have hψc : HasCompactSupport (fun t => φ (y - t)) :=
        hc.comp_homeomorph (Homeomorph.subLeft y)
      have hsub : ∀ (g : Plane → ℝ), ContDiff ℝ ∞ g → ∀ (v t : Plane),
          fderiv ℝ (fun t => g (y - t)) t v = -fderiv ℝ g (y - t) v := by
        intro g hg v t
        have h1 := (hg.differentiable (by simp) (y - t)).hasFDerivAt.comp t
          ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub y)
        rw [show (fun t => g (y - t)) = g ∘ HSub.hSub y from rfl, h1.fderiv]
        simp
      have hlap : ∀ t, lap e (fun t => φ (y - t)) t
          = ∑ j, fderiv ℝ (fun b => fderiv ℝ φ b (e j)) (y - t) (e j) := by
        intro t
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (fun a => fderiv ℝ (fun t => φ (y - t)) a (e j))
            = -fun a => (fun b => fderiv ℝ φ b (e j)) (y - a) := by
          funext a; exact hsub φ hφ (e j) a
        rw [this, fderiv_neg, neg_apply,
          hsub (fun b => fderiv ℝ φ b (e j)) (hφd φ hφ _), neg_neg]
      have h0 := hΔ _ hψ hψc
      simp only [hlap, Finset.mul_sum] at h0
      rw [integral_finsetSum _ fun j _ => hex j] at h0
      rw [lap, ← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd2, convolution_eq_swap]
      simp only [mul_apply', mul_comm]
    · have : Tendsto (fun x => ∫ t, φ t * h (x - t)) (cocompact Plane)
          (𝓝 (∫ t : Plane, φ t * 0)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun t => |φ t| * M)
          (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x =>
            Eventually.of_forall fun t => ?_) ((hint φ hφ hc).abs.mul_const M)
          (Eventually.of_forall fun t => ?_)
        · exact (hφ.continuous.mul (hh.comp (continuous_sub_left x))).aestronglyMeasurable
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
        · refine (hinf.comp ?_).const_mul _
          have := (Homeomorph.subRight t).isClosedEmbedding.tendsto_cocompact
          exact this
      simp only [mul_zero, integral_zero] at this
      exact this
  have hae : ∀ᵐ y : Plane, h y = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hl fun g hg hgc => ?_
    have h0 := hmoll (fun t => g (-t)) (hg.comp contDiff_neg)
      (hgc.comp_homeomorph (Homeomorph.neg Plane)) 0
    rw [convolution_def] at h0
    simp only [mul_apply', zero_sub] at h0
    rw [integral_neg_eq_self (fun t => g t * h t)] at h0
    exact h0
  exact congrFun ((Continuous.ae_eq_iff_eq volume hh continuous_const).1 hae) x

/-! ### Local `L¹` masses of translates of an `L^p` function -/

/-- Hölder on a compact set for a translate of `g`. -/
lemma lintegral_translate_le {g : Plane → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hg : AEStronglyMeasurable g volume) (K : Set Plane) (x : Plane) :
    ∫⁻ w in K, ‖g (w + x)‖ₑ ≤ eLpNorm g p volume * volume K ^ (1 - 1 / p.toReal) := by
  have hmp := measurePreserving_add_right (volume : Measure Plane) x
  have hm : AEStronglyMeasurable (fun w => g (w + x)) volume := hg.comp_measurePreserving hmp
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) hp1 hm.restrict
  rw [eLpNorm_one_eq_lintegral_eNorm hm.restrict, Measure.restrict_apply_univ] at h1
  refine h1.trans ?_
  rw [ENNReal.toReal_one, div_one]
  gcongr
  exact (eLpNorm_restrict_le _ _ _ _).trans_eq (eLpNorm_comp_measurePreserving hg hmp)

/-- The local `L¹` mass of an `L^p` function, `1 ≤ p < ∞`, vanishes at infinity. -/
lemma tendsto_lintegral_translate {g : Plane → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hg : MemLp g p volume) {K : Set Plane} (hK : IsCompact K) :
    Tendsto (fun x => ∫⁻ w in K, ‖g (w + x)‖ₑ) (cocompact Plane) (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set r := p.toReal with hr
  have hr1 : 1 ≤ r := by simpa using ENNReal.toReal_mono hp hp1
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hgm := hg.aestronglyMeasurable
  have hfin : ∫⁻ y, ‖g y‖ₑ ^ r ≠ ⊤ :=
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp hgm).1 hg.eLpNorm_lt_top).ne
  have h1 : Tendsto (fun x => ∫⁻ y, K.indicator (fun _ => (1 : ℝ≥0∞)) (y - x) * ‖g y‖ₑ ^ r)
      (cocompact Plane) (𝓝 (∫⁻ _ : Plane, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun y => ‖g y‖ₑ ^ r)
      (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x =>
        Eventually.of_forall fun y => ?_) hfin (Eventually.of_forall fun y => ?_)
    · exact (((measurable_const.indicator hK.measurableSet).comp
        (measurable_id.sub_const x)).aemeasurable).mul (hgm.eNorm.pow_const _)
    · exact (mul_le_mul_left (indicator_le_self' (by simp) _) _).trans_eq (one_mul _)
    · refine tendsto_const_nhds.congr' ?_
      have := (Homeomorph.subLeft y).isClosedEmbedding.tendsto_cocompact hK.compl_mem_cocompact
      filter_upwards [this] with x hx
      have hx' : y - x ∉ K := hx
      rw [indicator_of_notMem hx', zero_mul]
  rw [lintegral_zero] at h1
  have h2 : ∀ x, eLpNorm (fun w => g (w + x)) p (volume.restrict K)
      = (∫⁻ y, K.indicator (fun _ => (1 : ℝ≥0∞)) (y - x) * ‖g y‖ₑ ^ r) ^ (1 / r) := by
    intro x
    have hmp := measurePreserving_add_right (volume : Measure Plane) x
    have hm : AEStronglyMeasurable (fun w => g (w + x)) volume := hgm.comp_measurePreserving hmp
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm.restrict,
      ← lintegral_indicator hK.measurableSet,
      ← lintegral_add_right_eq_self
        (fun y => K.indicator (fun _ => (1 : ℝ≥0∞)) (y - x) * ‖g y‖ₑ ^ r) x]
    congr 1
    refine lintegral_congr fun w => ?_
    rw [add_sub_cancel_right]
    by_cases hw : w ∈ K <;> simp [hw, hr]
  have h3 : Tendsto (fun x => eLpNorm (fun w => g (w + x)) p (volume.restrict K))
      (cocompact Plane) (𝓝 0) := by
    simp only [h2]
    have := h1.ennrpow_const (1 / r)
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this
  have hexp : 0 ≤ 1 - 1 / r := by
    rw [sub_nonneg, div_le_one hr0]; exact hr1
  have h4 : Tendsto (fun x => eLpNorm (fun w => g (w + x)) p (volume.restrict K)
      * volume K ^ (1 - 1 / r)) (cocompact Plane) (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := volume K ^ (1 - 1 / r)) h3
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hexp hK.measure_lt_top.ne))
    rwa [zero_mul] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
    fun x => ?_
  have hm : AEStronglyMeasurable (fun w => g (w + x)) volume :=
    hgm.comp_measurePreserving (measurePreserving_add_right _ x)
  have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) hp1 hm.restrict
  rw [eLpNorm_one_eq_lintegral_eNorm hm.restrict, Measure.restrict_apply_univ,
    ENNReal.toReal_one, div_one] at this
  exact this

/-! ### Mollification -/

/-- The mollification of an `L^p` function, `1 ≤ p < ∞`, is bounded and vanishes at infinity. -/
lemma conv_bounded_tendsto_of_memLp {φ h : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hh : MemLp h p volume) :
    (∃ M : ℝ, ∀ x, |(φ ⋆[mul ℝ ℝ, volume] h) x| ≤ M) ∧
      Tendsto (φ ⋆[mul ℝ ℝ, volume] h) (cocompact Plane) (𝓝 0) := by
  set u := φ ⋆[mul ℝ ℝ, volume] h with hu_def
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hK : IsCompact (tsupport φ) := hc
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hbound : ∀ x, ‖u x‖ₑ ≤ ENNReal.ofReal Mφ * ∫⁻ w in -tsupport φ, ‖h (w + x)‖ₑ := by
    intro x
    have h1 : ‖u x‖ₑ ≤ ∫⁻ t, ‖φ t * h (x - t)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    refine h1.trans ?_
    rw [← lintegral_neg_eq_self (fun t => ‖φ t * h (x - t)‖ₑ),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator hK.neg.measurableSet]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ -tsupport φ
    · rw [indicator_of_mem hw, sub_neg_eq_add, add_comm x, eNorm_mul]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hMφ _)
    · have hw' : -w ∉ tsupport φ := fun h => hw (Set.mem_neg.2 h)
      simp [image_eq_zero_of_notMem_tsupport hw']
  set M : ℝ≥0∞ := ENNReal.ofReal Mφ *
    (eLpNorm h p volume * volume (-tsupport φ) ^ (1 - 1 / p.toReal))
    with hMdef
  have hMt : M ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hh.eLpNorm_ne_top ?_)
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hK.neg.measure_lt_top.ne
    rw [sub_nonneg, div_le_one (one_pos.trans_le hr1)]; exact hr1
  refine ⟨⟨M.toReal, fun x => ?_⟩, ?_⟩
  · have h1 : ‖u x‖ₑ ≤ M := by
      refine (hbound x).trans ?_
      rw [hMdef]
      gcongr
      exact lintegral_translate_le hp1 hh.aestronglyMeasurable _ x
    rw [← Real.norm_eq_abs, ← toReal_eNorm]
    exact ENNReal.toReal_mono hMt h1
  · rw [tendsto_zero_iff_eNorm_tendsto_zero]
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Mφ)
      (tendsto_lintegral_translate hp1 hp hh hK.neg) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) hbound

/-- The mollification of a weakly harmonic function is weakly harmonic. -/
lemma integral_conv_mul_lap_eq_zero {φ h : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hl : LocallyIntegrable h volume)
    (hΔ : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ x, h x * lap e ψ x = 0)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, (φ ⋆[mul ℝ ℝ, volume] h) x * lap e ψ x = 0 := by
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hK : IsCompact (tsupport φ) := hc
  have hlapc : Continuous (lap e ψ) := by
    unfold lap
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous_fderiv
      (by simp))).clm_apply continuous_const
  have hlapcs : HasCompactSupport (lap e ψ) := by
    have : lap e ψ = (fun x => fderiv ℝ (fun y => fderiv ℝ ψ y (e 0)) x (e 0))
        + fun x => fderiv ℝ (fun y => fderiv ℝ ψ y (e 1)) x (e 1) := by
      funext x; simp [lap, Fin.sum_univ_two]
    rw [this]
    exact ((hψc.fderiv_apply ℝ (e 0)).fderiv_apply ℝ (e 0)).add
      ((hψc.fderiv_apply ℝ (e 1)).fderiv_apply ℝ (e 1))
  have hlapi : Integrable (lap e ψ) := hlapc.integrable_of_hasCompactSupport hlapcs
  have htr : ∀ t : Plane, ∫ x, h (x - t) * lap e ψ x = 0 := by
    intro t
    have h1 := hΔ (fun z => ψ (z + t)) (hψ.comp (contDiff_id.add contDiff_const))
      (hψc.comp_homeomorph (Homeomorph.addRight t))
    have h2 : ∀ z, lap e (fun z => ψ (z + t)) z = lap e ψ (z + t) := by
      intro z
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun a => fderiv ℝ (fun z => ψ (z + t)) a (e j))
          = fun a => (fun b => fderiv ℝ ψ b (e j)) (a + t) := by
        funext a
        exact congrArg (fun L : Plane →L[ℝ] ℝ => L (e j))
          (fderiv_comp_add_right (𝕜 := ℝ) (f := ψ) (x := a) t)
      rw [this]
      exact congrArg (fun L : Plane →L[ℝ] ℝ => L (e j))
        (fderiv_comp_add_right (𝕜 := ℝ) (f := fun b => fderiv ℝ ψ b (e j)) (x := z) t)
    simp only [h2] at h1
    rw [← integral_add_right_eq_self (fun x => h (x - t) * lap e ψ x) t]
    simpa only [add_sub_cancel_right] using h1
  have hprod : Integrable (Function.uncurry fun (x t : Plane) => φ t * h (x - t) * lap e ψ x)
      (volume.prod volume) := by
    have hQ : IsCompact (tsupport (lap e ψ) - tsupport φ) := by
      rw [sub_eq_add_neg]
      exact IsCompact.add hlapcs hK.neg
    set h' : Plane → ℝ := (tsupport (lap e ψ) - tsupport φ).indicator h with hh'
    have hh'i : Integrable h' :=
      (integrable_indicator_iff hQ.measurableSet).2 (hl.integrableOn_isCompact hQ)
    have h2 : Integrable (fun q : Plane × Plane => φ q.2 * (h' (q.1 - q.2) * lap e ψ q.1))
        (volume.prod volume) := by
      obtain ⟨Mψ, hMψ⟩ := hlapc.bounded_above_of_compact_support hlapcs
      have h3 := Integrable.convolution_integrand (mul ℝ ℝ) hφi hh'i
      have h4 := h3.mul_bdd (c := Mψ) (g := fun q : Plane × Plane => lap e ψ q.1)
        (hlapc.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun q => hMψ _)
      refine h4.congr (Eventually.of_forall fun q => ?_)
      simp only [mul_apply']
      ring
    refine h2.congr (Eventually.of_forall fun q => ?_)
    obtain ⟨x, t⟩ := q
    simp only [Function.uncurry_apply_pair]
    by_cases hx : x ∈ tsupport (lap e ψ)
    · by_cases ht : t ∈ tsupport φ
      · rw [hh', indicator_of_mem (Set.sub_mem_sub hx ht)]; ring
      · simp [image_eq_zero_of_notMem_tsupport ht]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h3 : ∀ x, (φ ⋆[mul ℝ ℝ, volume] h) x * lap e ψ x
      = ∫ t, φ t * h (x - t) * lap e ψ x := by
    intro x
    rw [convolution_def, integral_mul_const]
    rfl
  simp only [h3]
  rw [integral_integral_swap hprod]
  have h4 : ∀ t, ∫ x, φ t * h (x - t) * lap e ψ x = 0 := by
    intro t
    simp only [mul_assoc]
    rw [integral_const_mul, htr, mul_zero]
  simp only [h4, integral_zero]

/-! ### Liouville in `L^p` -/

/-- **Liouville**: a weakly harmonic function in `L^p(ℝ²)`, `1 ≤ p < ∞`, vanishes a.e. -/
theorem ae_eq_zero_of_weakly_harmonic {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {h : Plane → ℝ}
    (hh : MemLp h p volume)
    (hΔ : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ x, h x * lap e ψ x = 0) :
    h =ᵐ[volume] 0 := by
  have hl : LocallyIntegrable h volume := hh.locallyIntegrable hp1
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hl fun g hg hgc => ?_
  set φ : Plane → ℝ := fun t => g (-t) with hφdef
  have hφ : ContDiff ℝ ∞ φ := hg.comp contDiff_neg
  have hc : HasCompactSupport φ := hgc.comp_homeomorph (Homeomorph.neg Plane)
  set u := φ ⋆[mul ℝ ℝ, volume] h with hu_def
  have hucont : Continuous u := hc.continuous_convolution_left (mul ℝ ℝ) hφ.continuous hl
  obtain ⟨⟨M, hM⟩, hinf⟩ := conv_bounded_tendsto_of_memLp hφ hc hp1 hp hh
  have hu0 : u 0 = 0 := eq_zero_of_weakly_harmonic_of_tendsto hucont hM hinf
    (fun ψ hψ hψc => integral_conv_mul_lap_eq_zero hφ hc hl hΔ hψ hψc) 0
  rw [hu_def, convolution_def] at hu0
  simp only [mul_apply', zero_sub, hφdef] at hu0
  have := integral_neg_eq_self (fun t => g t * h t) (volume : Measure Plane)
  simp only [smul_eq_mul]
  rw [← this, ← hu0]

end Magnetic
