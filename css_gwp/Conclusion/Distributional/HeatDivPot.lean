module

public import css_gwp.Conclusion.Distributional.HeatDivPot.Grad

/-!
# The electric potential `∫_s^S ∂^j e^{σΔ} f_j dσ`

Properties of `heatDivPot S s f` for `f_j ∈ L² + L^{6/5}`: it is in `L²`, depends continuously on
`s` and on `f`, it has the expected derivative in `s` against test functions, its Laplacian is
`∂^j (e^{sΔ} - e^{SΔ}) f_j` in the sense of distributions, and the second derivatives of
`e^{τΔ}` applied to its value at `s = 0` are `O(τ^{-5/6})` in `L²`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic

open Magnetic.Heat

private lemma sum_normSum_ne_top {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) : (∑ j, normSum 2 (6 / 5) (f j)) ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun j _ => (hf j).ne

/-- `heatDivPot S s f ∈ L²`, and it depends Lipschitz continuously on `f ∈ L² + L^{6/5}`,
uniformly in `s ∈ [0, S]`. -/
theorem heatDivPot_sub_le {S : ℝ} (hS : 0 < S) : ∃ C : ℝ≥0, ∀ f g : Fin 2 → Plane → ℝ,
    (∀ j, normSum 2 (6 / 5) (f j) < ⊤) → (∀ j, normSum 2 (6 / 5) (g j) < ⊤) → ∀ s ∈ Icc 0 S,
      MemLp (heatDivPot S s f) 2 volume ∧
      eLpNorm (fun x => heatDivPot S s f x - heatDivPot S s g x) 2 volume ≤
        C * ∑ j, normSum 2 (6 / 5) (fun x => f j x - g j x) := by
  obtain ⟨C, hC⟩ := eLpNorm_lintegral_divHeat_le hS
  obtain ⟨C', hC'⟩ := eLpNorm_divHeat_le hS
  obtain ⟨D, hD⟩ := eLpNorm_heatDivPot_increment_le hS
  refine ⟨C' * (6 * S ^ (1 / 6 : ℝ)).toNNReal, fun f g hf hg s hs => ?_⟩
  have mem : ∀ f : Fin 2 → Plane → ℝ, (∀ j, normSum 2 (6 / 5) (f j) < ⊤) →
      MemLp (heatDivPot S s f) 2 volume := by
    intro f hf
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    have h := hD f hf s S hs.1 hs.2 le_rfl
    have e0 : (fun x => heatDivPot S s f x - heatDivPot S S f x) = heatDivPot S s f := by
      funext x
      simp [heatDivPot]
    rw [e0] at h
    exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (sum_normSum_ne_top hf).lt_top) ENNReal.ofReal_lt_top)
  refine ⟨mem f hf, ?_⟩
  set u : Fin 2 → Plane → ℝ := fun j x => f j x - g j x with hu
  set N : ℝ≥0∞ := ∑ j, normSum 2 (6 / 5) (u j) with hN
  have hsub : Ioc s S ⊆ Ioi 0 := fun σ hσ => hs.1.trans_lt hσ.1
  have esub : ∀ σ, 0 < σ → ∀ x, divHeat f σ x - divHeat g σ x = divHeat u σ x := by
    intro σ hσ x
    simp only [divHeat, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have af := heatAdm_of_normSum_lt_top (hf j)
    have ag := heatAdm_of_normSum_lt_top (hg j)
    simp only [dheat]
    rw [← integral_sub (integrable_dHeatKernel_smul af j hσ x)
      (integrable_dHeatKernel_smul ag j hσ x)]
    exact integral_congr_ae (Eventually.of_forall fun y => (smul_sub _ _ _).symm)
  have mu : AEStronglyMeasurable (fun q : ℝ × Plane => divHeat u q.1 q.2)
      ((volume.restrict (Ioc s S)).prod volume) := by
    refine ((aestronglyMeasurable_divHeat_prod hf hsub measurableSet_Ioc).sub
      (aestronglyMeasurable_divHeat_prod hg hsub measurableSet_Ioc)).congr ?_
    rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q hq
    exact esub q.1 (hsub hq.1) q.2
  have hle : eLpNorm (fun x => heatDivPot S s f x - heatDivPot S s g x) 2 volume ≤
      eLpNorm (fun x => ∫⁻ σ in Ioc s S, ‖divHeat u σ x‖ₑ) 2 volume := by
    refine eLpNorm_mono_eNorm_ae ((mem f hf).sub (mem g hg)).aestronglyMeasurable ?_
    filter_upwards [ae_integrableOn_divHeat hf hS, ae_integrableOn_divHeat hg hS] with x h1 h2
    have i1 : IntegrableOn (fun σ => divHeat f σ x) (Ioc s S) volume :=
      h1.mono_set (Ioc_subset_Ioc hs.1 le_rfl)
    have i2 : IntegrableOn (fun σ => divHeat g σ x) (Ioc s S) volume :=
      h2.mono_set (Ioc_subset_Ioc hs.1 le_rfl)
    rw [heatDivPot_eq_setIntegral hf hs.1 hs.2, heatDivPot_eq_setIntegral hg hs.1 hs.2,
      ← integral_sub i1 i2, eNorm_eq_self,
      setIntegral_congr_fun measurableSet_Ioc fun σ hσ => esub σ (hsub hσ) x]
    exact eNorm_integral_le_lintegral_eNorm _
  refine hle.trans ((Existence.eLpNorm_lintegral_le (G := fun σ x => ‖divHeat u σ x‖ₑ)
    (ν := volume.restrict (Ioc s S)) mu.eNorm ENNReal.one_lt_two ENNReal.ofNat_ne_top).trans ?_)
  by_cases hNt : N = ⊤
  · rw [hNt, ENNReal.mul_top]
    · exact le_top
    have h0 : ∀ j, normSum 2 (6 / 5) (u j) < ⊤ := by
      intro j
      obtain ⟨a, ha, ha'⟩ := exists_split_of_normSum_lt_top (hf j)
      obtain ⟨b, hb, hb'⟩ := exists_split_of_normSum_lt_top (hg j)
      refine (iInf_le _ (a - b)).trans_lt (ENNReal.add_lt_top.2 ⟨(ha.sub hb).eLpNorm_lt_top, ?_⟩)
      have e1 : (fun x => u j x - (a - b) x) =
          (fun x => f j x - a x) - fun x => g j x - b x := by
        funext x
        simp only [hu, Pi.sub_apply]
        ring
      rw [e1]
      exact (ha'.sub hb').eLpNorm_lt_top
    exact absurd hNt (sum_normSum_ne_top h0)
  have hNfin : ∀ j, normSum 2 (6 / 5) (u j) < ⊤ := fun j =>
    (Finset.single_le_sum (f := fun j => normSum 2 (6 / 5) (u j)) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans_lt (lt_top_iff_ne_top.2 hNt)
  have h1 : ∫⁻ σ in Ioc s S, eLpNorm (fun x => ‖divHeat u σ x‖ₑ) 2 volume ≤
      ∫⁻ σ in Ioc 0 S, C' * N * ENNReal.ofReal (σ ^ (-(5 / 6) : ℝ)) := by
    refine (lintegral_mono_set (Ioc_subset_Ioc hs.1 le_rfl)).trans
      (setLIntegral_mono' measurableSet_Ioc fun σ hσ => ?_)
    have hm : AEStronglyMeasurable (divHeat u σ) volume := by
      rw [divHeat_eq_sum]
      exact Finset.aestronglyMeasurable_sum _ fun j _ =>
        (continuous_dheat (heatAdm_of_normSum_lt_top (hNfin j)) j hσ.1).aestronglyMeasurable
    rw [eLpNorm_eNorm _ hm]
    refine (hC' u hNfin σ hσ).trans_eq ?_
    ring
  refine h1.trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top hNt),
    lintegral_rpow_neg_five_sixth le_rfl hS.le, Real.zero_rpow (by norm_num), sub_zero,
    ENNReal.coe_mul]
  change (C' : ℝ≥0∞) * N * ENNReal.ofReal (6 * S ^ (1 / 6 : ℝ)) =
    (C' : ℝ≥0∞) * ENNReal.ofReal (6 * S ^ (1 / 6 : ℝ)) * N
  ring

/-- `s ↦ heatDivPot S s f` is continuous from `[0, S]` to `L²`. -/
theorem tendsto_heatDivPot {S : ℝ} (hS : 0 < S) {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {s : ℝ} (hs : s ∈ Icc 0 S) :
    Tendsto (fun r => eLpNorm (fun x => heatDivPot S r f x - heatDivPot S s f x) 2 volume)
      (𝓝[Icc 0 S] s) (𝓝 0) := by
  obtain ⟨C, hC⟩ := eLpNorm_heatDivPot_increment_le hS
  set N : ℝ≥0∞ := ∑ j, normSum 2 (6 / 5) (f j) with hN
  have hb : Tendsto (fun r : ℝ => (C : ℝ≥0∞) * N *
      ENNReal.ofReal (6 * |r ^ (1 / 6 : ℝ) - s ^ (1 / 6 : ℝ)|)) (𝓝[Icc 0 S] s) (𝓝 0) := by
    have h1 : Continuous fun r : ℝ => 6 * |r ^ (1 / 6 : ℝ) - s ^ (1 / 6 : ℝ)| :=
      continuous_const.mul
        (((Real.continuous_rpow_const (by norm_num)).sub continuous_const).abs)
    have h2 := ENNReal.tendsto_ofReal (h1.tendsto s)
    simp only [sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero] at h2
    have h3 := ENNReal.Tendsto.const_mul h2 (a := (C : ℝ≥0∞) * N)
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top (sum_normSum_ne_top hf)))
    rw [mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rcases le_total r s with h | h
  · refine (hC f hf r s hr.1 h hs.2).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    rw [abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  · have e1 : (fun x => heatDivPot S r f x - heatDivPot S s f x) =
        -fun x => heatDivPot S s f x - heatDivPot S r f x := by
      funext x
      simp
    rw [e1, eLpNorm_neg]
    refine (hC f hf s r hs.1 h hr.2).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

/-- `∂_s ∫ A(s) ψ = ∑ j, ∫ e^{sΔ} f_j ∂_jψ`, where `A(s) = heatDivPot S s f`. -/
theorem hasDerivAt_heatDivPot {S : ℝ} {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    HasDerivAt (fun r => ∫ x, heatDivPot S r f x * ψ x)
      (∑ j, ∫ x, heat s (f j) x * fderiv ℝ ψ x (e j)) s := by
  have hS : 0 < S := hs.1.trans hs.2
  have hψ2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hc
  set Φ : ℝ → ℝ := fun σ => ∫ x, divHeat f σ x * ψ x with hΦ
  have hcont : ContinuousOn Φ (Ioi 0) := continuousOn_integral_divHeat hf hψ.continuous hc
  have hint : IntervalIntegrable Φ volume s S := by
    refine (intervalIntegrable_integral_divHeat hf hS hψ2).mono_set ?_
    rw [uIcc_of_le hs.2.le, uIcc_of_le hS.le]
    exact Icc_subset_Icc hs.1.le le_rfl
  have h1 := intervalIntegral.integral_hasDerivAt_left hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi s hs.1) (hcont.continuousAt (Ioi_mem_nhds hs.1))
  have e1 : -Φ s = ∑ j, ∫ x, heat s (f j) x * fderiv ℝ ψ x (e j) := by
    simp only [hΦ, integral_divHeat_mul hf hs.1 hψ hc, neg_neg]
  rw [e1] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  exact integral_heatDivPot_mul hf hS hr.1.le hr.2.le hψ2

private lemma integral_heatDivPot_planeLap {S : ℝ} {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {s : ℝ} (hs : 0 < s) (hsS : s ≤ S) :
    ∫ σ in s..S, ∫ x, divHeat f σ x * planeLap ψ x =
      ∑ j, ∫ x, (heat s (f j) x - heat S (f j) x) * fderiv ℝ ψ x (e j) := by
  set W : ℝ → ℝ := fun σ => ∑ j, ∫ x, heat σ (f j) x * fderiv ℝ ψ x (e j) with hW
  have hφ : ∀ j : Fin 2, Continuous (fun x => fderiv ℝ ψ x (e j)) := fun j =>
    (contDiff_dirDeriv hψ (e j)).continuous
  have hφc : ∀ j : Fin 2, HasCompactSupport (fun x => fderiv ℝ ψ x (e j)) := fun j =>
    hc.fderiv_apply (𝕜 := ℝ) (e j)
  have ha := fun j => heatAdm_of_normSum_lt_top (hf j)
  have hΔ := (contDiff_planeLap hψ).continuous
  have hΔc := hasCompactSupport_planeLap hc
  have hder : ∀ σ, 0 < σ →
      HasDerivAt W (-∫ x, divHeat f σ x * planeLap ψ x) σ := by
    intro σ hσ
    have h1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun j _ =>
      hasDerivAt_integral_heat_mul (ha j) (hφ j) (hφc j) hσ
    refine h1.congr_deriv ?_
    have i1 : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
        Integrable (fun x => dheat j σ (f j) x * planeLap ψ x) volume := fun j _ =>
      ((continuous_dheat (ha j) j hσ).mul hΔ).integrable_of_hasCompactSupport hΔc.mul_left
    simp only [divHeat, Finset.sum_mul (s := Finset.univ) (f := fun j => dheat j σ (f j) _)]
    rw [integral_finsetSum _ i1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_lap_mul_dirDeriv (contDiff_heat (ha j) hσ) hψ hc]
    simp only [fderiv_heat_apply (ha j) hσ]
  have hsub : uIcc s S ⊆ Ioi 0 := by
    rw [uIcc_of_le hsS]
    exact fun σ hσ => hs.trans_le hσ.1
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ hσ => hder σ (hsub hσ))
    ((continuousOn_integral_divHeat hf hΔ hΔc).mono hsub).intervalIntegrable.neg
  rw [intervalIntegral.integral_neg] at h2
  have h3 : ∫ σ in s..S, ∫ x, divHeat f σ x * planeLap ψ x = W s - W S := by linarith
  rw [h3, hW]
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have i : ∀ σ, 0 < σ → Integrable (fun x => heat σ (f j) x * fderiv ℝ ψ x (e j)) volume :=
    fun σ hσ => ((continuous_heat (ha j) hσ).mul (hφ j)).integrable_of_hasCompactSupport
      (hφc j).mul_left
  rw [← integral_sub (i s hs) (i S (hs.trans_le hsS))]
  exact integral_congr_ae (Eventually.of_forall fun x => (sub_mul _ _ _).symm)

/-- `ΔA(s) = ∂^j (e^{sΔ} - e^{SΔ}) f_j` for `0 < s < S`, `A(s) = heatDivPot S s f`. -/
theorem heatDivPot_planeLap {S : ℝ} {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {s : ℝ} (hs : s ∈ Ioo 0 S) :
    ∫ x, heatDivPot S s f x * planeLap ψ x =
      ∑ j, ∫ x, (heat s (f j) x - heat S (f j) x) * fderiv ℝ ψ x (e j) := by
  have h2 : MemLp (planeLap ψ) 2 volume :=
    (contDiff_planeLap hψ).continuous.memLp_of_hasCompactSupport (hasCompactSupport_planeLap hc)
  rw [integral_heatDivPot_mul hf (hs.1.trans hs.2) hs.1.le hs.2.le h2]
  exact integral_heatDivPot_planeLap hf hψ hc hs.1 hs.2.le

/-- `ΔA(0) = ∂^j (f_j - e^{SΔ} f_j)`, `A(0) = heatDivPot S 0 f`. -/
theorem heatDivPot_zero_planeLap {S : ℝ} (hS : 0 < S) {f : Fin 2 → Plane → ℝ}
    (hf : ∀ j, normSum 2 (6 / 5) (f j) < ⊤) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, heatDivPot S 0 f x * planeLap ψ x =
      ∑ j, ∫ x, (f j x - heat S (f j) x) * fderiv ℝ ψ x (e j) := by
  have hΔ2 : MemLp (planeLap ψ) 2 volume :=
    (contDiff_planeLap hψ).continuous.memLp_of_hasCompactSupport (hasCompactSupport_planeLap hc)
  have hφ : ∀ j : Fin 2, Continuous (fun x => fderiv ℝ ψ x (e j)) := fun j =>
    (contDiff_dirDeriv hψ (e j)).continuous
  have hφc : ∀ j : Fin 2, HasCompactSupport (fun x => fderiv ℝ ψ x (e j)) := fun j =>
    hc.fderiv_apply (𝕜 := ℝ) (e j)
  have ha := fun j => heatAdm_of_normSum_lt_top (hf j)
  set Φ : ℝ → ℝ := fun σ => ∫ x, divHeat f σ x * planeLap ψ x with hΦ
  rw [integral_heatDivPot_mul hf hS le_rfl hS.le hΔ2]
  change ∫ σ in (0 : ℝ)..S, Φ σ = _
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 S] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hS]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hII : IntervalIntegrable Φ volume 0 S := intervalIntegrable_integral_divHeat hf hS hΔ2
  have t1 : Tendsto (fun s => ∫ σ in s..S, Φ σ) (𝓝[>] 0) (𝓝 (∫ σ in (0 : ℝ)..S, Φ σ)) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (a := 0) (b := S)
      (f := Φ) (μ := volume) (by
        rw [uIcc_of_le hS.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).1 hII)
    rw [uIcc_of_le hS.le] at h
    exact (h 0 ⟨le_rfl, hS.le⟩).mono_left hle
  have t2 : Tendsto (fun s => ∫ σ in s..S, Φ σ) (𝓝[>] 0)
      (𝓝 (∑ j, ((∫ x, f j x * fderiv ℝ ψ x (e j)) -
        ∫ x, heat S (f j) x * fderiv ℝ ψ x (e j)))) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun j _ =>
      (tendsto_integral_heat_mul (hf j) (hφ j) (hφc j)).sub_const
        (∫ x, heat S (f j) x * fderiv ℝ ψ x (e j))
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    rw [integral_heatDivPot_planeLap hf hψ hc hs.1 hs.2.le]
    refine Finset.sum_congr rfl fun j _ => ?_
    have i : ∀ σ, 0 < σ → Integrable (fun x => heat σ (f j) x * fderiv ℝ ψ x (e j)) volume :=
      fun σ hσ => ((continuous_heat (ha j) hσ).mul (hφ j)).integrable_of_hasCompactSupport
        (hφc j).mul_left
    rw [← integral_sub (i s hs.1) (i S hS)]
    exact integral_congr_ae (Eventually.of_forall fun x => (sub_mul _ _ _).symm)
  rw [tendsto_nhds_unique t1 t2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have i1 : Integrable (fun x => f j x * fderiv ℝ ψ x (e j)) volume := by
    obtain ⟨g, hg, hh⟩ := exists_split_of_normSum_lt_top (hf j)
    have l1 : LocallyIntegrable (f j) volume := by
      have h := (hg.locallyIntegrable one_le_two).add
        (hh.locallyIntegrable one_le_six_div_five)
      have e1 : (g + fun x => f j x - g x) = f j := by
        funext x
        simp
      rwa [e1] at h
    have := l1.integrable_smul_right_of_hasCompactSupport (hφ j) (hφc j)
    simpa only [smul_eq_mul] using this
  have i2 : Integrable (fun x => heat S (f j) x * fderiv ℝ ψ x (e j)) volume :=
    ((continuous_heat (ha j) hS).mul (hφ j)).integrable_of_hasCompactSupport (hφc j).mul_left
  rw [← integral_sub i1 i2]
  exact integral_congr_ae (Eventually.of_forall fun x => (sub_mul _ _ _).symm)

/-- `‖∇² e^{τΔ} (A - B)‖₂ ≤ C τ^{-5/6} N(f - g)` for the potentials `A = heatDivPot S 0 f` and
`B = heatDivPot S 0 g` at `s = 0`. -/
theorem gradNorm_heat_heatDivPot_le {S : ℝ} (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ f g : Fin 2 → Plane → ℝ, (∀ j, normSum 2 (6 / 5) (f j) < ⊤) →
      (∀ j, normSum 2 (6 / 5) (g j) < ⊤) → ∀ τ : ℝ, 0 < τ →
      gradNorm 2 2 (heat τ fun x => heatDivPot S 0 f x - heatDivPot S 0 g x) ≤
        C * ENNReal.ofReal (τ ^ (-(5 / 6) : ℝ)) *
          ∑ j, normSum 2 (6 / 5) (fun x => f j x - g j x) := by
  obtain ⟨K, hK⟩ := eLpNorm_iterD_heat_potential_le hS
  obtain ⟨C0, hC0⟩ := eLpNorm_lintegral_divHeat_le hS
  obtain ⟨C1, hC1⟩ := eLpNorm_dheat_le_normSum hS
  refine ⟨4 * (K + 1), fun f g hf hg τ hτ => ?_⟩
  set u : Fin 2 → Plane → ℝ := fun j x => f j x - g j x with hu
  have hNu : ∀ j, normSum 2 (6 / 5) (u j) < ⊤ := by
    intro j
    obtain ⟨a, ha, ha'⟩ := exists_split_of_normSum_lt_top (hf j)
    obtain ⟨b, hb, hb'⟩ := exists_split_of_normSum_lt_top (hg j)
    refine (iInf_le _ (a - b)).trans_lt (ENNReal.add_lt_top.2 ⟨(ha.sub hb).eLpNorm_lt_top, ?_⟩)
    have e1 : (fun x => u j x - (a - b) x) =
        (fun x => f j x - a x) - fun x => g j x - b x := by
      funext x
      simp only [hu, Pi.sub_apply]
      ring
    rw [e1]
    exact (ha'.sub hb').eLpNorm_lt_top
  have au := fun j => heatAdm_of_normSum_lt_top (hNu j)
  have hsub : Ioc (0 : ℝ) S ⊆ Ioi 0 := fun σ hσ => hσ.1
  have hτ2 : 0 < τ / 2 := half_pos hτ
  set w : Fin 2 → Plane → ℝ := fun j x => ∫ σ in Ioc 0 S, dheat j σ (u j) x with hw
  -- each component of the potential
  have mj : ∀ j, AEStronglyMeasurable (fun q : ℝ × Plane => dheat j q.1 (u j) q.2)
      ((volume.restrict (Ioc 0 S)).prod volume) := by
    intro j
    have h := ((contDiffOn_dheat (au j) j).continuousOn.mono
      (prod_mono hsub subset_rfl)).aestronglyMeasurable (μ := volume.prod volume)
      (measurableSet_Ioc.prod MeasurableSet.univ)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
  have fj : ∀ j, ∫⁻ σ in Ioc 0 S, eLpNorm (dheat j σ (u j)) 2 volume < ⊤ := by
    intro j
    have h1 : ∫⁻ σ in Ioc 0 S, eLpNorm (dheat j σ (u j)) 2 volume ≤ ∫⁻ σ in Ioc 0 S,
        C1 * normSum 2 (6 / 5) (u j) * ENNReal.ofReal (σ ^ (-(5 / 6) : ℝ)) :=
      setLIntegral_mono' measurableSet_Ioc fun σ hσ => (hC1 (u j) j σ hσ).trans_eq (by ring)
    refine h1.trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top (hNu j).ne),
      lintegral_rpow_neg_five_sixth le_rfl hS.le]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (hNu j))
      ENNReal.ofReal_lt_top
  have wL : ∀ j, MemLp (w j) 2 volume := by
    intro j
    have hwm : AEStronglyMeasurable (w j) volume := (mj j).prod_swap.integral_prod_right'
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    have hle : eLpNorm (w j) 2 volume ≤
        eLpNorm (fun x => ∫⁻ σ in Ioc 0 S, ‖dheat j σ (u j) x‖ₑ) 2 volume := by
      refine eLpNorm_mono_eNorm_ae hwm (Eventually.of_forall fun x => ?_)
      rw [eNorm_eq_self]
      exact eNorm_integral_le_lintegral_eNorm _
    refine hle.trans_lt ?_
    refine (Existence.eLpNorm_lintegral_le (G := fun σ x => ‖dheat j σ (u j) x‖ₑ)
      (ν := volume.restrict (Ioc 0 S)) (mj j).eNorm ENNReal.one_lt_two
      ENNReal.ofNat_ne_top).trans_lt ?_
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun σ hσ => ?_) (fj j)
    exact (eLpNorm_eNorm _ (continuous_dheat (au j) j hσ.1).aestronglyMeasurable).le
  have eP : (fun x => heatDivPot S 0 f x - heatDivPot S 0 g x) =ᵐ[volume] w 0 + w 1 := by
    have ij : ∀ j, ∀ᵐ x, IntegrableOn (fun σ => dheat j σ (u j) x) (Ioc 0 S) volume := by
      intro j
      have h := ae_integrableOn_divHeat (f := fun i => if i = j then u j else 0) (S := S)
        (fun i => by
          split_ifs
          · exact hNu j
          · exact (iInf_le _ 0).trans_lt (by simp)) hS
      refine h.mono fun x hx => hx.congr_fun (fun σ _ => ?_) measurableSet_Ioc
      simp only [divHeat]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij, dheat]
      · simp
    filter_upwards [ae_integrableOn_divHeat hf hS, ae_integrableOn_divHeat hg hS, ij 0, ij 1]
      with x h1 h2 h3 h4
    rw [heatDivPot_eq_setIntegral hf le_rfl hS.le, heatDivPot_eq_setIntegral hg le_rfl hS.le,
      ← integral_sub h1 h2, Pi.add_apply, hw]
    dsimp only
    rw [← integral_add h3 h4]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
    have es : ∀ j, dheat j σ (u j) x = dheat j σ (f j) x - dheat j σ (g j) x := by
      intro j
      simp only [dheat]
      rw [← integral_sub
        (integrable_dHeatKernel_smul (heatAdm_of_normSum_lt_top (hf j)) j hσ.1 x)
        (integrable_dHeatKernel_smul (heatAdm_of_normSum_lt_top (hg j)) j hσ.1 x)]
      exact integral_congr_ae (Eventually.of_forall fun y => smul_sub _ _ _)
    simp only [divHeat, Fin.sum_univ_two, es]
    ring
  have eheat : (heat τ fun x => heatDivPot S 0 f x - heatDivPot S 0 g x) =
      heat τ (w 0 + w 1) := by
    funext x
    exact integral_congr_ae (eP.mono fun y hy => by simp only [hy])
  -- second derivatives as iterated first derivatives of the heat flow
  have rep : ∀ (a b : Fin 2) (v : Plane → ℝ), MemLp v 2 volume →
      iterD e [a, b] (heat τ v) = dheat a (τ / 2) (dheat b (τ / 2) v) := by
    intro a b v hv
    have hav := heatAdm_of_memLp one_le_two hv
    have hbv : MemLp (iterD e [b] (heat (τ / 2) v)) 2 volume :=
      memLp_iterD_heat [b] one_le_two le_rfl hv hτ2
    have e1 : iterD e [b] (heat (τ / 2) v) = dheat b (τ / 2) v :=
      funext fun x => fderiv_heat_apply hav hτ2 x b
    have e2 : heat (τ / 2 + τ / 2) v = heat τ v := by rw [add_halves]
    change iterD e [a] (iterD e [b] (heat τ v)) = _
    rw [← e2, iterD_heat_add [b] one_le_two hv hτ2 hτ2, ← e1]
    exact funext fun x => fderiv_heat_apply (heatAdm_of_memLp one_le_two hbv) hτ2 x a
  have hdL : ∀ (b : Fin 2) (v : Plane → ℝ), MemLp v 2 volume →
      MemLp (dheat b (τ / 2) v) 2 volume := by
    intro b v hv
    have e1 : iterD e [b] (heat (τ / 2) v) = dheat b (τ / 2) v :=
      funext fun x => fderiv_heat_apply (heatAdm_of_memLp one_le_two hv) hτ2 x b
    rw [← e1]
    exact memLp_iterD_heat [b] one_le_two le_rfl hv hτ2
  have dadd : ∀ (b : Fin 2) (v v' : Plane → ℝ), MemLp v 2 volume → MemLp v' 2 volume →
      dheat b (τ / 2) (v + v') = dheat b (τ / 2) v + dheat b (τ / 2) v' := by
    intro b v v' hv hv'
    funext x
    simp only [dheat, Pi.add_apply, smul_add]
    exact integral_add
      (integrable_dHeatKernel_smul (heatAdm_of_memLp one_le_two hv) b hτ2 x)
      (integrable_dHeatKernel_smul (heatAdm_of_memLp one_le_two hv') b hτ2 x)
  set T : ℝ≥0∞ := (K + 1 : ℝ≥0) * ENNReal.ofReal (τ ^ (-(5 / 6) : ℝ)) with hT
  have hT0 : T ≠ 0 := mul_ne_zero (ENNReal.coe_ne_zero.2 (by positivity))
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hτ _)).ne'
  have hTt : T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have one : ∀ (a b j : Fin 2),
      eLpNorm (iterD e [a, b] (heat τ (w j))) 2 volume ≤ T * normSum 2 (6 / 5) (u j) := by
    intro a b j
    refine le_mul_normSum hT0 hTt fun v hv hv' => ?_
    set v' : Plane → ℝ := fun x => u j x - v x with hv'def
    -- the contribution of one summand of the splitting
    have part : ∀ (z : Plane → ℝ) (q : ℝ≥0∞), q = 2 ∨ q = 6 / 5 → MemLp z q volume →
        MemLp (fun x => ∫ σ in Ioc 0 S, dheat j σ z x) 2 volume ∧
        (∀ᵐ x, IntegrableOn (fun σ => dheat j σ z x) (Ioc 0 S) volume) ∧
        eLpNorm (iterD e [a, b] (heat τ fun x => ∫ σ in Ioc 0 S, dheat j σ z x)) 2 volume ≤
          T * eLpNorm z q volume := by
      intro z q hq hz
      have hNz : normSum 2 (6 / 5) z < ⊤ := by
        refine lt_of_le_of_lt ?_ hz.eLpNorm_lt_top
        rcases hq with rfl | rfl
        · refine (iInf_le _ z).trans_eq ?_
          simp
        · refine (iInf_le _ 0).trans_eq ?_
          simp
      set F : Fin 2 → Plane → ℝ := fun i => if i = j then z else 0 with hF
      have hNF : ∀ i, normSum 2 (6 / 5) (F i) < ⊤ := by
        intro i
        simp only [hF]
        split_ifs
        · exact hNz
        · exact (iInf_le _ 0).trans_lt (by simp)
      have eF : ∀ σ x, divHeat F σ x = dheat j σ z x := by
        intro σ x
        simp only [divHeat, hF]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij, dheat]
        · simp
      have eFP : heatDivPot S 0 F = fun x => ∫ σ in Ioc 0 S, dheat j σ z x := by
        funext x
        rw [heatDivPot_eq_setIntegral hNF le_rfl hS.le]
        simp only [eF]
      refine ⟨?_, ?_, ?_⟩
      · rw [← eFP]
        obtain ⟨C, hC⟩ := heatDivPot_sub_le hS
        exact (hC F F hNF hNF 0 ⟨le_rfl, hS.le⟩).1
      · exact (ae_integrableOn_divHeat hNF hS).mono fun x hx =>
          hx.congr_fun (fun σ _ => eF σ x) measurableSet_Ioc
      · refine (hK z q hq hz a b j τ hτ).trans (mul_le_mul_left (mul_le_mul_left ?_ _) _)
        exact ENNReal.coe_le_coe.2 le_self_add
    obtain ⟨p1, i1, b1⟩ := part v 2 (Or.inl rfl) hv
    obtain ⟨p2, i2, b2⟩ := part v' (6 / 5) (Or.inr rfl) hv'
    have esum : w j =ᵐ[volume] (fun x => ∫ σ in Ioc 0 S, dheat j σ v x) +
        fun x => ∫ σ in Ioc 0 S, dheat j σ v' x := by
      filter_upwards [i1, i2] with x h1 h2
      simp only [hw, Pi.add_apply]
      rw [← integral_add h1 h2]
      refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
      simp only [dheat]
      rw [← integral_add
        (integrable_dHeatKernel_smul (heatAdm_of_memLp one_le_two hv) j hσ.1 x)
        (integrable_dHeatKernel_smul (heatAdm_of_memLp one_le_six_div_five hv') j hσ.1 x)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hv'def, smul_eq_mul]
      ring
    have eh : heat τ (w j) = heat τ ((fun x => ∫ σ in Ioc 0 S, dheat j σ v x) +
        fun x => ∫ σ in Ioc 0 S, dheat j σ v' x) :=
      funext fun x => integral_congr_ae (esum.mono fun y hy => by simp only [hy])
    rw [eh, rep a b _ (p1.add p2), dadd b _ _ p1 p2,
      dadd a _ _ (hdL b _ p1) (hdL b _ p2), ← rep a b _ p1, ← rep a b _ p2, mul_add]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add b1 b2)
  have two : ∀ a b : Fin 2, eLpNorm (iterD e [a, b] (heat τ (w 0 + w 1))) 2 volume ≤
      T * ∑ j, normSum 2 (6 / 5) (u j) := by
    intro a b
    rw [rep a b _ ((wL 0).add (wL 1)), dadd b _ _ (wL 0) (wL 1),
      dadd a _ _ (hdL b _ (wL 0)) (hdL b _ (wL 1)), ← rep a b _ (wL 0), ← rep a b _ (wL 1),
      Fin.sum_univ_two, mul_add]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (one a b 0) (one a b 1))
  rw [eheat]
  unfold gradNorm
  refine (Finset.sum_le_sum (g := fun _ => T * ∑ j, normSum 2 (6 / 5) (u j))
    fun J _ => ?_).trans_eq ?_
  · have e1 : List.ofFn J = [J 0, J 1] := by simp [List.ofFn_succ]
    rw [e1]
    exact two (J 0) (J 1)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      hT, ENNReal.coe_mul, ENNReal.coe_ofNat]
    push_cast
    ring

end Magnetic
