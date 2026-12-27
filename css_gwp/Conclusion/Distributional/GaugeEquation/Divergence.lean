module

public import css_gwp.Conclusion.Distributional.GaugeEquation.Source
public import css_gwp.Conclusion.Distributional.HeatDivPot
import css_gwp.Difference.WeakEnergy.Continuity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The divergence of `A` along a reduced solution

By Ampère's law, `div A(t) - div A(0) = ∫₀^t ∂^j e^{SΔ} F_{tj}(r) dr`, which is the heat flow at
time `S / 2` of a function of `L²` depending in a Lipschitz way on `t`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.GaugeEquation

open Magnetic.Heat

/-! ### The equation for the divergence -/

/-- A function of `L² + L^{6/5}` is locally integrable. -/
theorem locallyIntegrable_of_normSum {u : Plane → ℝ} (hu : normSum 2 (6 / 5) u < ⊤) :
    LocallyIntegrable u := by
  obtain ⟨g, hg, hh⟩ := exists_split_of_normSum_lt_top hu
  have h := (hg.locallyIntegrable one_le_two).add (hh.locallyIntegrable one_le_six_div_five)
  have e1 : (g + fun x => u x - g x) = u := by
    funext x
    simp
  rwa [e1] at h

variable {lam S T : ℝ} {X : ℝ → FEConfig}

/-- `∂_t ∫ div A ψ = ∫ (∑_j ∂_j e^{SΔ}F_{tj}) ψ`. -/
theorem hasDerivAt_integral_divA (hS : 0 < S) (h : IsReducedCT lam S (Icc 0 T) X)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => ∫ x, divA (X r) x * ψ x)
      (∫ x, divHeat (X t).elecField S x * ψ x) t := by
  have hti : t ∈ interior (Icc 0 T) := by rwa [interior_Icc]
  have hdψ : ∀ j : Fin 2, ContDiff ℝ ∞ fun x => fderiv ℝ ψ x (e j) := fun j =>
    (hψ.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  have hdc : ∀ j : Fin 2, HasCompactSupport fun x => fderiv ℝ ψ x (e j) := fun j =>
    hc.fderiv_apply ℝ (e j)
  have hfin : ∀ j, normSum 2 (6 / 5) ((X t).elecField j) < ⊤ := fun j =>
    (X t).normSum_elecField_lt_top j
  have hP : MemLp ((X t).elecPot S 0) 2 volume := by
    obtain ⟨C, hC⟩ := heatDivPot_sub_le hS
    exact (hC _ _ hfin hfin 0 ⟨le_rfl, hS.le⟩).1
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    h.ampere j _ (hdψ j) (hdc j) t hti
  have h2 := hsum.neg
  have e1 : (fun r => ∫ x, divA (X r) x * ψ x) =
      fun r => -∑ j, ∫ x, (X r).a j x * fderiv ℝ ψ x (e j) :=
    funext fun r => integral_divA_mul (X r) hψ hc
  rw [e1]
  refine h2.congr_deriv ?_
  have iE : ∀ j, Integrable fun x => (X t).elecField j x * fderiv ℝ ψ x (e j) := fun j =>
    (locallyIntegrable_of_normSum (hfin j)).integrable_smul_right_of_hasCompactSupport
      (hdψ j).continuous (hdc j)
  have iH : ∀ j, Integrable fun x => heat S ((X t).elecField j) x * fderiv ℝ ψ x (e j) :=
    fun j => ((contDiff_heat (heatAdm_of_normSum_lt_top (hfin j)) hS).continuous.mul
      (hdψ j).continuous).integrable_of_hasCompactSupport (hdc j).mul_left
  have iP : ∀ j : Fin 2, Integrable fun x => (X t).elecPot S 0 x *
      fderiv ℝ (fun y => fderiv ℝ ψ y (e j)) x (e j) := fun j =>
    MemLp.integrable_mul (p := 2) (q := 2) hP
      ((((hdψ j).continuous_fderiv (by simp)).clm_apply
        continuous_const).memLp_of_hasCompactSupport
        ((hdc j).fderiv_apply ℝ (e j)))
  have hlap : ∑ j : Fin 2, ∫ x, (X t).elecPot S 0 x *
      fderiv ℝ (fun y => fderiv ℝ ψ y (e j)) x (e j) =
      ∫ x, (X t).elecPot S 0 x * planeLap ψ x := by
    rw [← integral_finsetSum _ fun j _ => iP j]
    simp only [planeLap, Finset.mul_sum]
  have hz := heatDivPot_zero_planeLap hS hfin hψ hc
  have hz' : ∫ x, (X t).elecPot S 0 x * planeLap ψ x =
      (∑ j, ∫ x, (X t).elecField j x * fderiv ℝ ψ x (e j)) -
        ∑ j, ∫ x, heat S ((X t).elecField j) x * fderiv ℝ ψ x (e j) := by
    refine hz.trans ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_sub (iE j) (iH j)]
    simp only [sub_mul]
  rw [Finset.sum_sub_distrib, hlap, hz', sub_sub_cancel,
    sum_integral_heat_mul_fderiv hfin hS hψ hc, neg_neg]

/-- `div A(t) - div A(0) = e^{(S/2)Δ} W(t)` with `W` Lipschitz in `t` with values in `L²`. -/
theorem exists_divA_repr (hT : 0 < T) (hS : 0 < S) (h : IsReducedCT lam S (Icc 0 T) X) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ W' : ℝ → Plane → ℝ, (∀ t, MemLp (W' t) 2 volume) ∧
      (∀ s t, eLpNorm (fun x => W' t x - W' s x) 2 volume ≤ B * ENNReal.ofReal |t - s|) ∧
      ∀ t ∈ Icc 0 T,
        (fun x => divA (X t) x - divA (X 0) x) =ᵐ[volume] heat (S / 2) (W' t) := by
  -- the path, extended constantly outside `[0, T]`
  set Z : ℝ → FEConfig := fun r => X (projIcc 0 T hT.le r) with hZdef
  have hZ : Continuous Z := h.continuousOn.comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun r => (projIcc 0 T hT.le r).2
  have hZX : ∀ r ∈ Icc 0 T, Z r = X r := fun r hr => by
    simp only [hZdef, projIcc_of_mem hT.le hr]
  obtain ⟨M, hM⟩ := exists_elecField_bound h.continuousOn
  have hMZ : ∀ r, ∑ j, normSum 2 (6 / 5) ((Z r).elecField j) ≤ M := fun r =>
    hM _ (projIcc 0 T hT.le r).2
  have hfin : ∀ (Y : FEConfig) j, normSum 2 (6 / 5) (Y.elecField j) < ⊤ := fun Y j =>
    Y.normSum_elecField_lt_top j
  set σ : ℝ := S / 2 with hσdef
  have hσ : 0 < σ := by positivity
  have hσσ : σ + σ = S := by rw [hσdef]; ring
  -- the two sources
  obtain ⟨w', hw'def⟩ : ∃ w' : ℝ → Plane → ℝ, w' = fun r => divHeat (Z r).elecField σ :=
    ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ → Plane → ℝ, w = fun r => divHeat (Z r).elecField S :=
    ⟨_, rfl⟩
  have hw'c : Continuous (Function.uncurry w') := by
    rw [hw'def]
    exact continuous_divHeat_path hZ hσ
  have hwc : Continuous (Function.uncurry w) := by
    rw [hwdef]
    exact continuous_divHeat_path hZ hS
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, ∀ r x, ‖w' r x‖ ≤ K' := by
    rw [hw'def]
    exact exists_norm_divHeat_path_le hMZ hσ
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ r x, ‖w r x‖ ≤ K := by
    rw [hwdef]
    exact exists_norm_divHeat_path_le hMZ hS
  -- `L²` bound for `w'`
  obtain ⟨C₀, hC₀⟩ := eLpNorm_dheat_le_normSum hσ
  set B : ℝ≥0∞ := C₀ * ENNReal.ofReal (σ ^ (-(5 / 6) : ℝ)) * M with hBdef
  have hBt : B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      ENNReal.coe_ne_top
  have hB : ∀ r, eLpNorm (w' r) 2 volume ≤ B := by
    intro r
    have e1 : w' r = ∑ j, dheat j σ ((Z r).elecField j) := by
      funext x
      simp only [hw'def, divHeat, Finset.sum_apply]
    rw [e1]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    refine (Finset.sum_le_sum fun j _ => hC₀ _ j σ ⟨hσ, le_rfl⟩).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (hMZ r) _
  obtain ⟨W', hW'def⟩ : ∃ W' : ℝ → Plane → ℝ, W' = fun t x => ∫ r in (0 : ℝ)..t, w' r x :=
    ⟨_, rfl⟩
  -- `‖W'(t) - W'(s)‖₂ ≤ B |t - s|`
  have hW'd : ∀ s t, eLpNorm (fun x => W' t x - W' s x) 2 volume ≤ B * ENNReal.ofReal |t - s| := by
    intro s t
    rw [hW'def]
    exact eLpNorm_intervalIntegral_sub_le hw'c hB s t
  have hW'0 : ∀ x, W' 0 x = 0 := fun x => by simp only [hW'def, intervalIntegral.integral_same]
  have hW'm : ∀ t, MemLp (W' t) 2 volume := by
    intro t
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    have h1 := hW'd 0 t
    simp only [hW'0, sub_zero] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top hBt.lt_top ENNReal.ofReal_lt_top)
  have had : ∀ t, HeatAdm (W' t) := fun t => heatAdm_of_memLp one_le_two (hW'm t)
  -- `e^{σΔ} W'(t) = ∫₀^t w`
  have hheat : ∀ t x, heat σ (W' t) x = ∫ r in (0 : ℝ)..t, w r x := by
    intro t x
    have hk : Integrable fun y => heatKernel σ (x - y) := integrable_heatKernel_sub hσ x
    have h1 := integral_intervalIntegral_mul hw'c hK' hk 0 t
    have h2 : heat σ (W' t) x = ∫ y, W' t y * heatKernel σ (x - y) := by
      unfold heat
      simp only [smul_eq_mul, mul_comm]
    rw [h2]
    simp only [hW'def]
    refine h1.trans (intervalIntegral.integral_congr fun r _ => ?_)
    have h3 : ∫ y, w' r y * heatKernel σ (x - y) = heat σ (w' r) x := by
      unfold heat
      simp only [smul_eq_mul, mul_comm]
    rw [h3]
    simp only [hw'def, hwdef]
    rw [heat_divHeat (hfin (Z r)) hσ x, hσσ]
  -- `div A(t) - div A(0) = e^{σΔ} W'(t)`
  have hD : ∀ t ∈ Icc 0 T,
      (fun x => divA (X t) x - divA (X 0) x) =ᵐ[volume] heat σ (W' t) := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hcont : Continuous (heat σ (W' t)) := continuous_heat (had t) hσ
    refine ae_eq_of_integral_contDiff_smul_eq
      (((memLp_divA (X t)).sub (memLp_divA (X 0))).locallyIntegrable one_le_two)
      hcont.locallyIntegrable fun ψ hψ hc => ?_
    simp only [smul_eq_mul, mul_comm (ψ _)]
    have hψ2 : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hc
    have hψ1 : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hc
    have hi : ∀ Y : FEConfig, Integrable fun x => divA Y x * ψ x := fun Y =>
      MemLp.integrable_mul (p := 2) (q := 2) (memLp_divA Y) hψ2
    set Φ : ℝ → ℝ := fun r => ∫ x, divA (Z r) x * ψ x with hΦ
    have hΦc : Continuous Φ := by
      refine continuous_iff_continuousAt.2 fun r₀ => ?_
      refine tendsto_integral_of_L1' _ (Eventually.of_forall fun r => hi (Z r)) ?_
      have h1 := ENNReal.Tendsto.mul_const (b := eLpNorm ψ 2 volume)
        (tendsto_eLpNorm_divA (hZ.tendsto r₀)) (Or.inr hψ2.eLpNorm_ne_top)
      rw [zero_mul] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ => zero_le) fun r => ?_
      have e1 : ((fun x => divA (Z r) x * ψ x) - fun x => divA (Z r₀) x * ψ x) =
          ψ • fun x => divA (Z r) x - divA (Z r₀) x := by
        funext x
        simp only [Pi.sub_apply, Pi.smul_apply', smul_eq_mul]
        ring
      rw [e1, mul_comm]
      exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hψ2.aestronglyMeasurable
        ((memLp_divA (Z r)).sub (memLp_divA (Z r₀))).aestronglyMeasurable
    have hder : ∀ r ∈ Ioo 0 t, HasDerivAt Φ (∫ x, w r x * ψ x) r := by
      intro r hr
      have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht.2⟩
      have h1 := hasDerivAt_integral_divA hS h hψ hc hrT
      have e1 : w r = divHeat (X r).elecField S := by
        simp only [hwdef, hZX r (Ioo_subset_Icc_self hrT)]
      rw [e1]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hrT.1 hrT.2] with q hq
      simp only [hΦ, hZX q (Ioo_subset_Icc_self hq)]
    have hftc : ∫ r in (0 : ℝ)..t, ∫ x, w r x * ψ x = Φ t - Φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hΦc.continuousOn hder
        ((continuous_integral_mul_of_bdd hwc hK hψ1).intervalIntegrable _ _)
    have h2 : ∫ x, heat σ (W' t) x * ψ x = ∫ r in (0 : ℝ)..t, ∫ x, w r x * ψ x := by
      simp only [hheat]
      exact integral_intervalIntegral_mul hwc hK hψ1 0 t
    rw [h2, hftc]
    simp only [hΦ, hZX t ht, hZX 0 h0, sub_mul]
    exact integral_sub (hi _) (hi _)
  refine ⟨B, hBt, W', hW'm, hW'd, fun t ht => ?_⟩
  exact hD t ht

end Magnetic.GaugeEquation
