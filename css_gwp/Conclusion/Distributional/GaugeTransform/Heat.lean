module

public import css_gwp.Conclusion.Distributional.Defs
public import css_gwp.Caloric.ExtDefs
import css_gwp.Caloric.CoulombGauge
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import css_gwp.Difference.GaussTransport.Identity

/-!
# The heat equation for the magnetic potential after the gauge transformation

* `FEConfig.heatPair_eq_elecField`: `ΔA_j + (nonlinear terms) = F_{tj} + ∂_j ∂^lA_l`, weakly.
* `hasDerivAt_integral_mul_of_tendsto_L2`: derivatives in `L²` may be tested against `L²`.
* `hasDerivAt_gaugeTransform_potential`: the heat equation of (CSS-DT) for the transformed
  potential.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

private theorem heat_test {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (v : Plane) : ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x v) ∧
      HasCompactSupport (fun x => fderiv ℝ ψ x v) :=
  ⟨(hψ.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const, hc.fderiv_apply ℝ v⟩

private theorem heat_memLp_test {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : MemLp ψ 2 volume :=
  hψ.continuous.memLp_of_hasCompactSupport hc

private theorem heat_int {f ψ : Plane → ℝ} (hf : LocallyIntegrable f) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) : Integrable (fun x => f x * ψ x) := by
  have h := hf.integrable_smul_left_of_hasCompactSupport hψ hc
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

/-- The two weak first derivatives of a function may be exchanged against test functions. -/
private theorem heat_exchange {A dm dn ψ : Plane → ℝ} {m n : Plane}
    (hm : HasWeakDeriv univ m A dm) (hn : HasWeakDeriv univ n A dn) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, dn x * fderiv ℝ ψ x m = ∫ x, dm x * fderiv ℝ ψ x n := by
  have h1 := hn.2.2 _ (heat_test hψ hc m).1 (heat_test hψ hc m).2 (subset_univ _)
  have h2 := hm.2.2 _ (heat_test hψ hc n).1 (heat_test hψ hc n).2 (subset_univ _)
  have hs : (fun x => fderiv ℝ (fun y => fderiv ℝ ψ y m) x n • A x) =
      fun x => fderiv ℝ (fun y => fderiv ℝ ψ y n) x m • A x := by
    funext x
    have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      ((hψ.fderiv_right (m := ∞) (by exact_mod_cast le_top)).differentiable (by simp)) x
    have h1 : ContDiffAt ℝ ∞ ψ x := hψ.contDiffAt
    have hsym := h1.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp [hsym.eq n m]
  rw [hs, h2] at h1
  have h3 := neg_injective h1
  simp only [smul_eq_mul] at h3
  simpa only [mul_comm] using h3.symm

private theorem heat_li_prod (Z : FEConfig) (j : Fin 2) :
    LocallyIntegrable (fun x => conj (Z.φ x) * Z.Dφ j x) := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (Z.memLp_restrict_φ K hK).star.integrable_mul ((Z.memLp_Dφ j).restrict K)

/-- The electric field of a finite-energy configuration is locally integrable. -/
theorem FEConfig.locallyIntegrable_elecField (Z : FEConfig) (j : Fin 2) :
    LocallyIntegrable (Z.elecField j) := by
  have him : ∀ k, LocallyIntegrable (Z.current k) := fun k => by
    refine locallyIntegrable_iff.2 fun K hK => ?_
    exact ((heat_li_prod Z k).integrableOn_isCompact hK).im
  have hre : LocallyIntegrable (fun x => (conj (Z.φ x) * Z.Dφ j x).re) := by
    refine locallyIntegrable_iff.2 fun K hK => ?_
    exact ((heat_li_prod Z j).integrableOn_isCompact hK).re
  have hsum : LocallyIntegrable (fun x => ∑ k, eps j k * Z.current k x) := by
    simp only [Fin.sum_univ_two]
    exact ((him 0).smul (eps j 0)).add ((him 1).smul (eps j 1))
  exact (hsum.neg.add hre).add ((Z.memLp_dG j).locallyIntegrable one_le_two)

/-- The right side of the heat equation of (CSS-DT) is the electric field plus `∂_j ∂^lA_l`,
tested against `ψ`. -/
theorem FEConfig.heatPair_eq_elecField (Z : FEConfig) (j : Fin 2) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Z.heatPair j ψ = (∫ x, Z.elecField j x * ψ x) -
      ∫ x, (Z.da 0 0 x + Z.da 1 1 x) * fderiv ℝ ψ x (e j) := by
  have hdc : ∀ l, Continuous (fun x => fderiv ℝ ψ x (e l)) := fun l =>
    (heat_test hψ hc (e l)).1.continuous
  have hds : ∀ l, HasCompactSupport (fun x => fderiv ℝ ψ x (e l)) := fun l =>
    (heat_test hψ hc (e l)).2
  have hda : ∀ l k m, Integrable (fun x => Z.da l k x * fderiv ℝ ψ x (e m)) := fun l k m =>
    heat_int ((Z.memLp_da l k).locallyIntegrable one_le_two) (hdc m) (hds m)
  have hF := FEConfig.hasWeakDeriv_F Z
  set w : Fin 2 → Plane → ℝ := fun k x => -((conj (Z.φ x) * Z.Dφ k x).re + Z.dG k x) with hw
  have hwi : ∀ k, Integrable (fun x => w k x * ψ x) := fun k =>
    heat_int (locallyIntegrableOn_univ.1 (hF k).2.1) hψ.continuous hc
  have hwF : ∀ k, ∫ x, w k x * ψ x = -∫ x, Z.F x * fderiv ℝ ψ x (e k) := by
    intro k
    have h := (hF k).2.2 ψ hψ hc (subset_univ _)
    simp only [smul_eq_mul] at h
    have e1 : ∫ x, Z.F x * fderiv ℝ ψ x (e k) = ∫ x, fderiv ℝ ψ x (e k) * Z.F x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    have e2 : ∫ x, w k x * ψ x = ∫ x, ψ x * w k x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [e1, e2, h, neg_neg]
  have hEi : Integrable (fun x => Z.elecField j x * ψ x) :=
    heat_int (Z.locallyIntegrable_elecField j) hψ.continuous hc
  have hsrc : ∫ x, Z.heatSource j x * ψ x =
      (∫ x, Z.elecField j x * ψ x) + ∑ k, eps j k * ∫ x, w k x * ψ x := by
    have e1 : (fun x => Z.heatSource j x * ψ x) = fun x =>
        Z.elecField j x * ψ x + ∑ k, eps j k * (w k x * ψ x) := by
      funext x
      simp only [FEConfig.heatSource, FEConfig.elecField, hw, Fin.sum_univ_two]
      ring
    rw [e1, integral_add hEi (integrable_finsetSum _ fun k _ => (hwi k).const_mul _),
      integral_finsetSum _ fun k _ => (hwi k).const_mul _]
    simp only [integral_const_mul]
  have hsi : Integrable (fun x => Z.heatSource j x * ψ x) := by
    have e1 : (fun x => Z.heatSource j x * ψ x) = fun x =>
        Z.elecField j x * ψ x + ∑ k, eps j k * (w k x * ψ x) := by
      funext x
      simp only [FEConfig.heatSource, FEConfig.elecField, hw, Fin.sum_univ_two]
      ring
    rw [e1]
    exact hEi.add (integrable_finsetSum _ fun k _ => (hwi k).const_mul _)
  have hlin : ∀ l, Integrable (fun x => fderiv ℝ ψ x (e l) * Z.da l j x) := fun l =>
    (hda l j l).congr (Eventually.of_forall fun x => mul_comm _ _)
  have hpair : Z.heatPair j ψ = -(∑ l, ∫ x, Z.da l j x * fderiv ℝ ψ x (e l)) +
      ∫ x, Z.heatSource j x * ψ x := by
    unfold FEConfig.heatPair
    rw [integral_add (f := fun x => -∑ l, fderiv ℝ ψ x (e l) * Z.da l j x)
      (integrable_finsetSum _ fun l _ => hlin l).neg hsi, integral_neg,
      integral_finsetSum _ fun l _ => hlin l]
    simp only [mul_comm]
  have hFi : ∀ k, ∫ x, Z.F x * fderiv ℝ ψ x (e k) =
      (∫ x, Z.da 0 1 x * fderiv ℝ ψ x (e k)) - ∫ x, Z.da 1 0 x * fderiv ℝ ψ x (e k) := by
    intro k
    rw [← integral_sub (hda 0 1 k) (hda 1 0 k)]
    simp only [FEConfig.F, sub_mul]
  have hsum : ∫ x, (Z.da 0 0 x + Z.da 1 1 x) * fderiv ℝ ψ x (e j) =
      (∫ x, Z.da 0 0 x * fderiv ℝ ψ x (e j)) + ∫ x, Z.da 1 1 x * fderiv ℝ ψ x (e j) := by
    rw [← integral_add (hda 0 0 j) (hda 1 1 j)]
    simp only [add_mul]
  rw [hpair, hsrc, hsum]
  simp only [hwF, hFi, Fin.sum_univ_two]
  fin_cases j
  · have h := heat_exchange (Z.weak_da 0 1) (Z.weak_da 1 1) hψ hc
    simp only [Fin.zero_eta, eps, ↓reduceIte, zero_ne_one]
    linear_combination h
  · have h := heat_exchange (Z.weak_da 0 0) (Z.weak_da 1 0) hψ hc
    simp only [Fin.mk_one, eps, ↓reduceIte, one_ne_zero]
    linear_combination -h

/-- A family which is differentiable in `L²` may be differentiated under the integral against a
function in `L²`. -/
theorem hasDerivAt_integral_mul_of_tendsto_L2 {𝕜 : Type*} [RCLike 𝕜] {t : ℝ}
    {u : ℝ → Plane → 𝕜} {u' w : Plane → 𝕜} (hu : ∀ᶠ r in 𝓝 t, MemLp (u r) 2 volume)
    (hu' : MemLp u' 2 volume) (hw : MemLp w 2 volume)
    (hd : Tendsto (fun r => eLpNorm (fun x => (r - t)⁻¹ • (u r x - u t x) - u' x) 2 volume)
      (𝓝[≠] t) (𝓝 0)) :
    HasDerivAt (fun r => ∫ x, u r x * w x) (∫ x, u' x * w x) t := by
  have ht : MemLp (u t) 2 volume := hu.self_of_nhds
  have hu1 : ∀ᶠ r in 𝓝[≠] t, MemLp (u r) 2 volume := hu.filter_mono nhdsWithin_le_nhds
  have hslope : ∀ᶠ r in 𝓝[≠] t,
      MemLp (fun x => (r - t)⁻¹ • (u r x - u t x)) 2 volume :=
    hu1.mono fun r hr => ((hr.sub ht).const_smul ((r - t)⁻¹)).ae_eq
      (Eventually.of_forall fun _ => rfl)
  have h1 : Tendsto (fun r => ∫ x, ((r - t)⁻¹ • (u r x - u t x)) * w x) (𝓝[≠] t)
      (𝓝 (∫ x, u' x * w x)) := by
    refine tendsto_integral_of_L1' _
      (hslope.mono fun r hr => hr.integrable_mul hw) ?_
    have h2 : Tendsto (fun r => eLpNorm (fun x => (r - t)⁻¹ • (u r x - u t x) - u' x) 2 volume *
        eLpNorm w 2 volume) (𝓝[≠] t) (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hd (Or.inr hw.eLpNorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) (hslope.mono fun r hr => ?_)
    have e1 : ((fun x => ((r - t)⁻¹ • (u r x - u t x)) * w x) - fun x => u' x * w x) =
        (fun x => (r - t)⁻¹ • (u r x - u t x) - u' x) • w := by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply', smul_eq_mul]
      ring
    rw [e1]
    exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      (hr.sub hu').aestronglyMeasurable hw.aestronglyMeasurable
  rw [hasDerivAt_iff_tendsto_slope]
  refine h1.congr' (hu1.mono fun r hr => ?_)
  have i1 : Integrable (fun x => u r x * w x) := hr.integrable_mul hw
  have i2 : Integrable (fun x => u t x * w x) := ht.integrable_mul hw
  rw [slope_def_module, ← integral_sub i1 i2, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_mul_assoc, sub_mul]

/-- **The heat equation of (CSS-DT)** for the gauge transformed potential: if `∂_tA_j` is
`F_{tj} + ∂_jP` weakly and `∂_tχ = Δχ + ∂^lA_l - P` in `L²`, then `A_j + ∂_jχ` solves the heat
equation of (CSS-DT). -/
theorem hasDerivAt_gaugeTransform_potential {t : ℝ} {X Y : ℝ → FEConfig} {g : ℝ → Gauge}
    {P χ' : Plane → ℝ} (j : Fin 2) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ)
    (hA : HasDerivAt (fun r => ∫ x, (X r).a j x * ψ x)
      ((∫ x, (X t).elecField j x * ψ x) - ∫ x, P x * fderiv ℝ ψ x (e j)) t)
    (hP : MemLp P 2 volume) (hY : ∀ᶠ r in 𝓝 t, IsGaugeTransform (g r) (X r) (Y r))
    (hχ : ∀ᶠ r in 𝓝 t, MemLp (g r).χ 2 volume)
    (hχ' : χ' =ᵐ[volume] fun x =>
      (∑ l, (g t).ddχ l l x) + ((X t).da 0 0 x + (X t).da 1 1 x - P x))
    (hd : Tendsto (fun r => eLpNorm (fun x => (r - t)⁻¹ * ((g r).χ x - (g t).χ x) - χ' x) 2
      volume) (𝓝[≠] t) (𝓝 0)) :
    HasDerivAt (fun r => ∫ x, (Y r).a j x * ψ x) ((Y t).heatPair j ψ) t := by
  have hdψ := heat_test hψ hc (e j)
  have hdψ2 := heat_memLp_test hdψ.1 hdψ.2
  have hΔ : MemLp (fun x => ∑ l, (g t).ddχ l l x) 2 volume :=
    memLp_finsetSum _ fun l _ => (g t).memLp_dd l l
  have hdiv : MemLp (fun x => (X t).da 0 0 x + (X t).da 1 1 x) 2 volume :=
    ((X t).memLp_da 0 0).add ((X t).memLp_da 1 1)
  have hχ'2 : MemLp χ' 2 volume := (hΔ.add (hdiv.sub hP)).ae_eq hχ'.symm
  have hchi := hasDerivAt_integral_mul_of_tendsto_L2 (u := fun r => (g r).χ) hχ hχ'2 hdψ2
    (by simpa only [smul_eq_mul] using hd)
  have htot := hA.sub hchi
  have hfun : (fun r => ∫ x, (Y r).a j x * ψ x) =ᶠ[𝓝 t] fun r =>
      (∫ x, (X r).a j x * ψ x) - ∫ x, (g r).χ x * fderiv ℝ ψ x (e j) := by
    filter_upwards [hY] with r hr
    have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
    have i1 : Integrable (fun x => (X r).a j x * ψ x) :=
      heat_int (((X r).memLp_a j).locallyIntegrable h4) hψ.continuous hc
    have i2 : Integrable (fun x => (g r).dχ j x * ψ x) :=
      heat_int (((g r).memLp_d j).locallyIntegrable h4) hψ.continuous hc
    have h1 := ((g r).weak_d j).2.2 ψ hψ hc (subset_univ _)
    simp only [smul_eq_mul] at h1
    have e1 : ∫ x, (g r).χ x * fderiv ℝ ψ x (e j) = -∫ x, (g r).dχ j x * ψ x := by
      simp only [mul_comm _ (ψ _), ← h1]
      simp only [mul_comm]
    rw [e1, sub_neg_eq_add, ← integral_add i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [hr.a j] with x hx
    rw [hx, add_mul]
  refine (htot.congr_of_eventuallyEq hfun).congr_deriv ?_
  have hYt : IsGaugeTransform (g t) (X t) (Y t) := hY.self_of_nhds
  obtain ⟨hda, -, -, hdG, hDφ⟩ := hYt.fields
  have hE : (Y t).elecField j =ᵐ[volume] (X t).elecField j := by
    filter_upwards [hYt.scalar, hDφ 0, hDφ 1, hdG j] with x h1 h2 h3 h4
    have key : ∀ k, conj ((Y t).φ x) * (Y t).Dφ k x = conj ((X t).φ x) * (X t).Dφ k x := by
      have hph : conj ((g t).phase x) * (g t).phase x = 1 := by
        rw [Complex.conj_mul', (g t).norm_phase]
        simp
      intro k
      have h5 : (Y t).Dφ k x = (g t).phase x * (X t).Dφ k x := by
        fin_cases k
        exacts [h2, h3]
      rw [h1, h5, map_mul]
      linear_combination (conj ((X t).φ x) * (X t).Dφ k x) * hph
    simp only [FEConfig.elecField, FEConfig.current, key, h4]
  rw [(Y t).heatPair_eq_elecField j hψ hc]
  have e1 : ∫ x, (Y t).elecField j x * ψ x = ∫ x, (X t).elecField j x * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [hE] with x hx
    rw [hx]
  have iP : Integrable (fun x => P x * fderiv ℝ ψ x (e j)) := hP.integrable_mul hdψ2
  have iC : Integrable (fun x => χ' x * fderiv ℝ ψ x (e j)) := hχ'2.integrable_mul hdψ2
  have e2 : ∫ x, ((Y t).da 0 0 x + (Y t).da 1 1 x) * fderiv ℝ ψ x (e j) =
      (∫ x, P x * fderiv ℝ ψ x (e j)) + ∫ x, χ' x * fderiv ℝ ψ x (e j) := by
    rw [← integral_add iP iC]
    refine integral_congr_ae ?_
    filter_upwards [hχ', hda 0 0, hda 1 1] with x h1 h2 h3
    rw [h1, h2, h3, Fin.sum_univ_two]
    ring
  rw [e1, e2]
  ring

end Magnetic
