module

public import css_gwp.Conclusion.Distributional.Defs
public import css_gwp.Conclusion.Distributional.HeatGauge.Defs
public import css_gwp.Introduction.Topology
public import css_gwp.Caloric.ExtDefs
import css_gwp.Conclusion.Distributional.HeatDivPot
import css_gwp.Conclusion.Distributional.ElecField
import css_gwp.Conclusion.Distributional.GaugeTransform.Config
import css_gwp.Conclusion.Distributional.GaugeTransform.Heat
import css_gwp.Conclusion.Distributional.GaugeTransform.Schrodinger

/-!
# The gauge transformation from caloric-temporal gauge to DeTurck gauge

`IsReducedCT.exists_solutionDT`: a finite-energy solution in caloric-temporal gauge, transformed
by the solution `χ` of `∂_tχ - Δχ = ∂^jA_j - A_t`, solves (CSS-DT).

* `GaugeTransform.Config`: the gauge transform of a configuration and its continuity in time.
* `GaugeTransform.Heat`: the heat equation for the potential.
* `GaugeTransform.WeakTest`, `GaugeTransform.WeakEquation`: the Schrödinger equation with test
  functions in `H¹ ∩ L^∞`.
* `GaugeTransform.Schrodinger`: the Schrödinger equation for the scalar field.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- **From caloric-temporal gauge to DeTurck gauge.** If `X` solves the equations at `s = 0` in
caloric-temporal gauge and `χ` solves `∂_tχ - Δχ = ∂^jA_j - A_t` with `χ(0) = 0`, then the gauge
transforms of `X(t)` by `χ(t)` form a finite-energy solution of (CSS-DT). Section 11. -/
theorem IsReducedCT.exists_solutionDT {lam S T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {X : ℝ → FEConfig} (h : IsReducedCT lam S (Icc 0 T) X) {g : ℝ → Gauge}
    (hg : IsHeatGauge T
      (fun t x => (X t).da 0 0 x + (X t).da 1 1 x - (X t).elecPot S 0 x) g) :
    ∃ Y : ℝ → FEConfig, IsSolutionDT lam (Icc 0 T) Y ∧
      ∀ t ∈ Icc 0 T, IsGaugeTransform (g t) (X t) (Y t) := by
  have _ := hT
  set Y : ℝ → FEConfig := fun t => (X t).gaugeApply (g t) with hYdef
  have hY : ∀ t, IsGaugeTransform (g t) (X t) (Y t) := fun t =>
    FEConfig.isGaugeTransform_gaugeApply _ _
  set P : ℝ → Plane → ℝ := fun t => (X t).elecPot S 0 with hPdef
  obtain ⟨C, hC⟩ := heatDivPot_sub_le hS
  have h0S : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
  have hE : ∀ t j, normSum 2 (6 / 5) ((X t).elecField j) < ⊤ := fun t j =>
    (X t).normSum_elecField_lt_top j
  have hP : ∀ t, MemLp (P t) 2 volume := fun t => (hC _ _ (hE t) (hE t) 0 h0S).1
  -- the interior of the time interval
  have hint : ∀ t ∈ Ioo (0 : ℝ) T, t ∈ interior (Icc (0 : ℝ) T) := fun t ht => by
    rwa [interior_Icc]
  have hX : ContinuousOn X (Ioo 0 T) := h.continuousOn.mono Ioo_subset_Icc_self
  have hPc : ∀ t ∈ Ioo (0 : ℝ) T,
      Tendsto (fun r => eLpNorm (fun x => P r x - P t x) 2 volume) (𝓝 t) (𝓝 0) := by
    intro t ht
    have hXt : Tendsto X (𝓝 t) (𝓝 (X t)) := hX.continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have hdist : Tendsto (fun r => distE (X r) (X t)) (𝓝 t) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_iff_edist_tendsto_0.1 hXt) (fun _ => zero_le) fun r => distE_le_edist _ _
    have h1 : Tendsto (fun r => ∑ j, normSum 2 (6 / 5)
        (fun x => (X r).elecField j x - (X t).elecField j x)) (𝓝 t) (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin 2))
        fun j _ => tendsto_distE_elecField hdist j
      simpa using h
    have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun r => (hC _ _ (hE r) (hE t) 0 h0S).2
  refine ⟨Y, ⟨?_, ?_, ?_⟩, fun t _ => hY t⟩
  · exact continuousOn_gaugeApply hlam h.continuousOn (fun t _ => hY t) hg.memLp hg.memLp_d
      hg.continuous
  · intro ψ hψ hc t ht
    rw [interior_Icc] at ht
    have hIcc : Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hcont := hg.continuous t (Ioo_subset_Icc_self ht)
    rw [nhdsWithin_eq_nhds.2 hIcc] at hcont
    exact hasDerivAt_gaugeTransform_scalar (P := P) (g := g) (Y := Y)
      (χ' := fun x => (∑ l, (g t).ddχ l l x) + ((X t).da 0 0 x + (X t).da 1 1 x - P t x))
      ht hX (fun s _ => hP s) hPc
      (fun ψ hψ hc s hs => h.schrodinger ψ hψ hc s (hint s hs)) (fun s _ => hY s)
      (fun s hs => hg.memLp s (Ioo_subset_Icc_self hs))
      (fun s hs => hg.memLp_d s (Ioo_subset_Icc_self hs)) hcont EventuallyEq.rfl
      (hg.heat t ht) hψ hc
  · intro j ψ hψ hc t ht
    have hA := h.ampere j ψ hψ hc t ht
    rw [interior_Icc] at ht
    have hIcc : ∀ᶠ r in 𝓝 t, r ∈ Icc (0 : ℝ) T := Icc_mem_nhds ht.1 ht.2
    exact hasDerivAt_gaugeTransform_potential (P := P t) (g := g) (X := X) (Y := Y)
      (χ' := fun x => (∑ l, (g t).ddχ l l x) + ((X t).da 0 0 x + (X t).da 1 1 x - P t x))
      j hψ hc hA (hP t) (Eventually.of_forall hY) (hIcc.mono fun r hr => hg.memLp r hr)
      EventuallyEq.rfl (hg.heat t ht)

end Magnetic
