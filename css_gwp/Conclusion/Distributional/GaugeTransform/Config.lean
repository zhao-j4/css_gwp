module

public import css_gwp.Conclusion.GaugeDiff.Sobolev
public import css_gwp.Introduction.Topology
public import css_gwp.Caloric.ExtDefs
import css_gwp.Conclusion.GaugeDiff
import css_gwp.Conclusion.Approximation
import css_gwp.Caloric.Energy
public import css_gwp.Caloric.CoulombGauge
import css_gwp.Difference.WeakEnergy.Continuity

/-!
# Gauge transforms of finite-energy configurations

* `FEConfig.gaugeApply g X`: the gauge transform `(A + ∇χ, e^{iχ}φ)` of `X`.
* `continuousOn_gaugeApply`: if `X ∈ C(I → 𝔈)` and `χ ∈ C(I → H²)`, then the gauge transform is
  in `C(I → 𝔈)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The Gauss tension field is unchanged by the gauge transformation. -/
theorem gaugeApply_tension_ae (X : FEConfig) (g : Gauge) :
    (fun x => gaussTension (fun x => g.phase x * X.φ x)
      (fun x => (X.da 0 1 x + g.ddχ 0 1 x) - (X.da 1 0 x + g.ddχ 1 0 x)) x) =ᵐ[volume] X.G := by
  filter_upwards [g.ae_ddχ_symm 0 1] with x hx
  simp only [gaussTension, FEConfig.G, FEConfig.F, norm_mul, g.norm_phase, one_mul, hx]
  ring

/-- The gauge transform `(A + ∇χ, e^{iχ}φ)` of a finite-energy configuration. -/
@[expose] noncomputable def FEConfig.gaugeApply (g : Gauge) (X : FEConfig) : FEConfig where
  a k x := X.a k x + g.dχ k x
  φ x := g.phase x * X.φ x
  da j k x := X.da j k x + g.ddχ j k x
  Dφ j x := g.phase x * X.Dφ j x
  dG := X.dG
  weak_da j k := HasWeakDeriv.add (X.weak_da j k) (g.weak_dd j k)
  weak_Dφ j := g.hasWeakCovD_phase (X.memLp_a j) X.memLp_restrict_φ (X.weak_Dφ j)
  weak_dG j := HasWeakDeriv.congr_ae (X.weak_dG j)
    (by rw [Measure.restrict_univ]; exact (gaugeApply_tension_ae X g).symm) EventuallyEq.rfl
  memLp_a k := (X.memLp_a k).add (g.memLp_d k)
  memLp_da j k := (X.memLp_da j k).add (g.memLp_dd j k)
  memLp_Dφ j := by
    refine (X.memLp_Dφ j).norm.mono' (g.aestronglyMeasurable_phase.mul
      (X.memLp_Dφ j).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    exact (by rw [norm_mul, g.norm_phase, one_mul] :
      ‖g.phase x * X.Dφ j x‖ = ‖X.Dφ j x‖).le
  memLp_charge := by
    have e : (fun x => 1 - ‖g.phase x * X.φ x‖ ^ 2) = fun x => 1 - ‖X.φ x‖ ^ 2 := by
      funext x
      rw [norm_mul, g.norm_phase, one_mul]
    rw [e]
    exact X.memLp_charge
  memLp_G := X.memLp_G.ae_eq (gaugeApply_tension_ae X g).symm
  memLp_dG := X.memLp_dG

/-- `gaugeApply g X` is the gauge transform of `X` by `g`. -/
theorem FEConfig.isGaugeTransform_gaugeApply (g : Gauge) (X : FEConfig) :
    IsGaugeTransform g X (X.gaugeApply g) :=
  ⟨fun _ => EventuallyEq.rfl, EventuallyEq.rfl⟩

/-- Along a filter on which the configurations converge in `dist_𝔈`, the abelian Higgs energy
stays bounded. -/
theorem FEConfig.exists_eventually_higgsEnergy_le {lam : ℝ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {X : ι → FEConfig} {Y : FEConfig}
    (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0)) :
    ∃ M : ℝ, ∀ᶠ i in l, (X i).higgsEnergy lam ≤ ENNReal.ofReal M := by
  obtain ⟨S, hS, hm⟩ := Y.exists_memE (one_half_pos (α := ℝ)) lam
  refine ⟨1 / 2 / S, eventually_iff_seq_eventually.2 fun u hu => ?_⟩
  filter_upwards [eventually_memE (hm S hS le_rfl) (h.comp hu)] with n hn
  exact (le_add_self.trans le_self_add).trans hn.le

/-- The gauge transform of a path in `C(I → 𝔈)` by gauge functions in `C(I → H²)` is in
`C(I → 𝔈)`. -/
theorem continuousOn_gaugeApply {lam : ℝ} (hlam : 0 < lam) {I : Set ℝ} {X Y : ℝ → FEConfig}
    {g : ℝ → Gauge} (hX : ContinuousOn X I) (hY : ∀ t ∈ I, IsGaugeTransform (g t) (X t) (Y t))
    (h2 : ∀ t ∈ I, MemLp (g t).χ 2 volume) (hd : ∀ t ∈ I, ∀ k, MemLp ((g t).dχ k) 2 volume)
    (hc : ∀ t ∈ I, Tendsto (fun r => (g r).hTwoDiff (g t)) (𝓝[I] t) (𝓝 0)) :
    ContinuousOn Y I := by
  intro t ht
  obtain ⟨C, hC⟩ := gauge_diff hlam
  have hXt : Tendsto X (𝓝[I] t) (𝓝 (X t)) := hX t ht
  have h0 : Tendsto (fun r => edist (X r) (X t)) (𝓝[I] t) (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 hXt
  have hdist : Tendsto (fun r => distE (X r) (X t)) (𝓝[I] t) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun r => distE_le_edist _ _
  obtain ⟨M, hM⟩ := FEConfig.exists_eventually_higgsEnergy_le (lam := lam) hdist
  set K : ℝ≥0∞ := (1 + ENNReal.ofReal M + (X t).higgsEnergy lam) ^ (1 / 2 : ℝ) with hK
  have hMt : (X t).higgsEnergy lam ≠ ⊤ := by
    obtain ⟨S, hS, hm⟩ := (X t).exists_memE (one_half_pos (α := ℝ)) lam
    exact (((le_add_self.trans le_self_add).trans_lt (hm S hS le_rfl)).trans
      ENNReal.ofReal_lt_top).ne
  have hKt : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩,
      hMt⟩)
  have hA : Tendsto (fun r => (C : ℝ≥0∞) * (distE (X r) (X t) + K * (g r).hTwoDiff (g t)))
      (𝓝[I] t) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := K) (hc t ht) (Or.inr hKt)
    have h3 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (hdist.add h1)
      (Or.inr ENNReal.coe_ne_top)
    simpa using h3
  have hY1 : Tendsto (fun r => distE (Y r) (Y t)) (𝓝[I] t) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hM, self_mem_nhdsWithin] with r hr hrI
    refine (hC _ _ _ _ _ _ (hY r hrI) (hY t ht) (h2 r hrI) (h2 t ht) (hd r hrI)
      (hd t ht)).trans ?_
    unfold Gauge.hTwoDiff
    rw [hK]
    gcongr
  have hG : Tendsto (fun r => eLpNorm (fun x => (Y r).G x - (Y t).G x) ⊤ volume) (𝓝[I] t)
      (𝓝 0) := by
    have h1 := FEConfig.tendsto_eLpNorm_G_top hXt
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hrI
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hY r hrI).fields.2.2.1, (hY t ht).fields.2.2.1] with x h3 h4
    rw [h3, h4]
  change Tendsto Y (𝓝[I] t) (𝓝 (Y t))
  rw [tendsto_iff_edist_tendsto_0]
  have h := hY1.add hG
  rw [add_zero] at h
  exact h

end Magnetic
