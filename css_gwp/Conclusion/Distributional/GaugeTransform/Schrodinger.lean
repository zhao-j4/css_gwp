module

public import css_gwp.Conclusion.Distributional.GaugeTransform.WeakEquation
public import css_gwp.Conclusion.GaugeDiff.Sobolev
public import css_gwp.Conclusion.Distributional.GaugeTransform.Heat
import css_gwp.Caloric.CoulombGauge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# The Schrödinger equation after the gauge transformation

`hasDerivAt_gaugeTransform_scalar`: if `(A, φ)` solves the Schrödinger equation with electric
potential `P` and `∂_tχ = Δχ + ∂^jA_j - P`, then `e^{iχ}φ` solves the Schrödinger equation of
(CSS-DT).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The test function `e^{iχ}ψ`. -/
private noncomputable def schrEta (g : Gauge) (ψ : Plane → ℝ) (x : Plane) : ℂ :=
  g.phase x * (ψ x : ℂ)

/-- The gradient of `e^{iχ}ψ`. -/
private noncomputable def schrDeta (g : Gauge) (ψ : Plane → ℝ) (j : Fin 2) (x : Plane) : ℂ :=
  g.phase x * (((fderiv ℝ ψ x (e j) : ℝ) : ℂ) + Complex.I * (g.dχ j x : ℂ) * (ψ x : ℂ))

private theorem schr_norm_eta (g : Gauge) (ψ : Plane → ℝ) (x : Plane) :
    ‖schrEta g ψ x‖ = ‖ψ x‖ := by
  rw [schrEta, norm_mul, g.norm_phase, one_mul, Complex.norm_real]

private theorem schr_memLp_eta (g : Gauge) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (p : ℝ≥0∞) : MemLp (schrEta g ψ) p volume := by
  refine (hψ.continuous.memLp_of_hasCompactSupport (p := p) (μ := volume) hc).norm.mono'
    (g.aestronglyMeasurable_phase.mul
      (Complex.continuous_ofReal.comp hψ.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  exact (schr_norm_eta g ψ x).le

private theorem schr_memLp_inner {g : Gauge} (hd : ∀ k, MemLp (g.dχ k) 2 volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (j : Fin 2) :
    MemLp (fun x => ((fderiv ℝ ψ x (e j) : ℝ) : ℂ) +
      Complex.I * (g.dχ j x : ℂ) * (ψ x : ℂ)) 2 volume := by
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have h1 : MemLp (fun x => ((fderiv ℝ ψ x (e j) : ℝ) : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp ((hψ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).memLp_of_hasCompactSupport
      (SobolevScalar.hasCompactSupport_ofReal (hc.fderiv_apply ℝ (e j)))
  have h2 : MemLp (fun x => Complex.I * (g.dχ j x : ℂ) * (ψ x : ℂ)) 2 volume := by
    have h3 : MemLp (fun x => Complex.I * (g.dχ j x : ℂ)) 2 volume :=
      ((hd j).ofReal (K := ℂ)).const_mul Complex.I
    refine (h3.norm.const_mul C).mono' (h3.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hψ.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, mul_comm, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  exact h1.add h2

private theorem schr_memLp_deta {g : Gauge} (hd : ∀ k, MemLp (g.dχ k) 2 volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (j : Fin 2) :
    MemLp (schrDeta g ψ j) 2 volume := by
  have h := schr_memLp_inner hd hψ hc j
  refine h.norm.mono' (g.aestronglyMeasurable_phase.mul h.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [schrDeta, norm_mul, g.norm_phase, one_mul]

private theorem schr_weak (g : Gauge) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (j : Fin 2) :
    HasWeakDeriv univ (e j) (schrEta g ψ) (schrDeta g ψ j) := by
  have hψc : ContDiff ℝ ∞ (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have h2 : HasWeakDeriv univ (e j) (fun x => (ψ x : ℂ))
      (fun x => ((fderiv ℝ ψ x (e j) : ℝ) : ℂ)) := by
    have h := hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
      (hψc.of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)
    have e1 : (fun x => fderiv ℝ (fun x => (ψ x : ℂ)) x (e j)) =
        fun x => ((fderiv ℝ ψ x (e j) : ℝ) : ℂ) := by
      funext x
      have h1 : HasFDerivAt (fun x => (ψ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ψ x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt
      rw [h1.fderiv]
      rfl
    rwa [e1] at h
  have hψl : LocallyIntegrable (fun x => ‖(ψ x : ℂ)‖) :=
    (Complex.continuous_ofReal.comp hψ.continuous).norm.locallyIntegrable
  have h0 : LocallyIntegrable (fun x => ‖g.phase x‖ * ‖(ψ x : ℂ)‖) := by
    simpa only [g.norm_phase, one_mul] using hψl
  have h1 : LocallyIntegrable
      (fun x => ‖Complex.I * (g.dχ j x : ℂ) * g.phase x‖ * ‖(ψ x : ℂ)‖) := by
    have h1 : LocallyIntegrable (g.dχ j) := (g.memLp_d j).locallyIntegrable (by norm_num)
    have h : LocallyIntegrable (fun x => ‖g.dχ j x‖) :=
      locallyIntegrable_iff.2 fun _ hK => (h1.integrableOn_isCompact hK).norm
    have h' := h.integrable_smul_left_of_hasCompactSupport hψ.continuous.norm hc.norm
    refine (h'.congr (Eventually.of_forall fun x => ?_)).locallyIntegrable
    simp only [smul_eq_mul]
    rw [norm_mul, norm_mul, Complex.norm_I, g.norm_phase, one_mul, mul_one, Complex.norm_real,
      Complex.norm_real, mul_comm]
  have h3 : LocallyIntegrable
      (fun x => ‖g.phase x‖ * ‖((fderiv ℝ ψ x (e j) : ℝ) : ℂ)‖) := by
    simp only [g.norm_phase, one_mul]
    exact (Complex.continuous_ofReal.comp ((hψ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).norm.locallyIntegrable
  have key := HasWeakDeriv.bilin (ContinuousLinearMap.mul ℝ ℂ) isOpen_univ
    (g.hasWeakDeriv_phase j) h2 (locallyIntegrableOn_univ.2 h0)
    (locallyIntegrableOn_univ.2 h1) (locallyIntegrableOn_univ.2 h3)
  simp only [ContinuousLinearMap.mul_apply'] at key
  have e1 : (fun x => Complex.I * (g.dχ j x : ℂ) * g.phase x * (ψ x : ℂ) +
      g.phase x * ((fderiv ℝ ψ x (e j) : ℝ) : ℂ)) = schrDeta g ψ j := by
    funext x
    simp only [schrDeta]
    ring
  rw [e1] at key
  exact key

/-- `e^{iχ}ψ` depends continuously on `χ ∈ H²`, in `L^∞` and with its gradient in `L²`. -/
private theorem schr_continuity {g : ℝ → Gauge} {t : ℝ}
    (hχ : ∀ᶠ r in 𝓝 t, MemLp (g r).χ 2 volume)
    (hd : ∀ᶠ r in 𝓝 t, ∀ k, MemLp ((g r).dχ k) 2 volume)
    (hc : Tendsto (fun r => (g r).hTwoDiff (g t)) (𝓝 t) (𝓝 0))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun r => eLpNorm (fun x => (g r).χ x - (g t).χ x) ⊤ volume) (𝓝 t) (𝓝 0) ∧
    Tendsto (fun r => eLpNorm (fun x => schrEta (g r) ψ x - schrEta (g t) ψ x) ⊤ volume)
      (𝓝 t) (𝓝 0) ∧
    ∀ j, Tendsto (fun r => eLpNorm (fun x => schrDeta (g r) ψ j x - schrDeta (g t) ψ j x) 2
      volume) (𝓝 t) (𝓝 0) := by
  have hχt := hχ.self_of_nhds
  have hdt := hd.self_of_nhds
  obtain ⟨Cs, hCs⟩ := Gauge.exists_hTwoDiff_bounds
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hs
  have zero : ∀ {f h : ℝ → ℝ≥0∞}, Tendsto h (𝓝 t) (𝓝 0) → (∀ᶠ r in 𝓝 t, f r ≤ h r) →
      Tendsto f (𝓝 t) (𝓝 0) := fun hh hle =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => zero_le) hle
  have hsup : Tendsto (fun r => eLpNorm (fun x => (g r).χ x - (g t).χ x) ⊤ volume) (𝓝 t)
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (Cs : ℝ≥0∞)) hc (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h
    refine zero h ?_
    filter_upwards [hχ, hd] with r h1 h2
    exact (hCs (g r) (g t) h1 hχt h2 hdt).1
  have hχm : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun x => (g r).χ x - (g t).χ x) volume :=
    hχ.mono fun r h => h.aestronglyMeasurable.sub hχt.aestronglyMeasurable
  have hph : ∀ r x, ‖(g r).phase x - (g t).phase x‖ ≤ ‖(g r).χ x - (g t).χ x‖ := by
    intro r x
    have e1 : (g r).phase x - (g t).phase x = (g t).phase x *
        (Complex.exp (Complex.I * (((g r).χ x - (g t).χ x : ℝ) : ℂ)) - 1) := by
      simp only [Gauge.phase]
      rw [mul_sub, mul_one, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [e1, norm_mul, (g t).norm_phase, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine ⟨hsup, ?_, fun j => ?_⟩
  · have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hsup
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    refine zero h ?_
    filter_upwards [hχm, hχ] with r h1 h2
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (((schr_memLp_eta (g r) hψ hs ⊤).sub (schr_memLp_eta (g t) hψ hs ⊤)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_) ⊤
    show ‖(g r).phase x * (ψ x : ℂ) - (g t).phase x * (ψ x : ℂ)‖ ≤ _
    rw [← sub_mul]
    rw [norm_mul, mul_comm, Complex.norm_real]
    exact mul_le_mul (hC x) (hph r x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  · have hI := schr_memLp_inner hdt hψ hs j
    have h1 := ENNReal.Tendsto.mul_const (b := eLpNorm (fun x =>
      ((fderiv ℝ ψ x (e j) : ℝ) : ℂ) + Complex.I * ((g t).dχ j x : ℂ) * (ψ x : ℂ)) 2 volume)
      hsup (Or.inr hI.eLpNorm_ne_top)
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hc
      (Or.inr ENNReal.ofReal_ne_top)
    have h := h1.add h2
    rw [zero_mul, mul_zero, add_zero] at h
    refine zero h ?_
    filter_upwards [hχm, hd] with r hm hdr
    have hdm : MemLp (fun x => (g r).dχ j x - (g t).dχ j x) 2 volume := (hdr j).sub (hdt j)
    set A : Plane → ℂ := fun x => ((g r).phase x - (g t).phase x) *
      (((fderiv ℝ ψ x (e j) : ℝ) : ℂ) + Complex.I * ((g t).dχ j x : ℂ) * (ψ x : ℂ)) with hA
    set B : Plane → ℂ := fun x => (g r).phase x *
      (Complex.I * (((g r).dχ j x - (g t).dχ j x : ℝ) : ℂ) * (ψ x : ℂ)) with hB
    have hAm : AEStronglyMeasurable A volume :=
      ((g r).aestronglyMeasurable_phase.sub (g t).aestronglyMeasurable_phase).mul
        hI.aestronglyMeasurable
    have hBm : AEStronglyMeasurable B volume :=
      (g r).aestronglyMeasurable_phase.mul
        ((aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
          hdm.aestronglyMeasurable)).mul
          (Complex.continuous_ofReal.comp hψ.continuous).aestronglyMeasurable)
    have e1 : (fun x => schrDeta (g r) ψ j x - schrDeta (g t) ψ j x) = A + B := by
      funext x
      simp only [hA, hB, schrDeta, Pi.add_apply]
      push_cast
      ring
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (r := 2)
        (φ := fun x => (g r).phase x - (g t).phase x)
        (f := fun x => ((fderiv ℝ ψ x (e j) : ℝ) : ℂ) +
          Complex.I * ((g t).dχ j x : ℂ) * (ψ x : ℂ))
        ((g r).aestronglyMeasurable_phase.sub (g t).aestronglyMeasurable_phase)
        hI.aestronglyMeasurable).trans ?_
      exact mul_le_mul' (eLpNorm_mono_ae
        ((g r).aestronglyMeasurable_phase.sub (g t).aestronglyMeasurable_phase)
        (Eventually.of_forall fun x => hph r x)) le_rfl
    · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := C)
        (g := fun x => (g r).dχ j x - (g t).dχ j x) hBm
        (Eventually.of_forall fun x => ?_) 2).trans ?_
      · simp only [hB, norm_mul, (g r).norm_phase, Complex.norm_I, one_mul, Complex.norm_real]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
      · refine mul_le_mul' le_rfl ?_
        unfold Gauge.hTwoDiff
        exact (Finset.single_le_sum (f := fun k =>
          eLpNorm (fun x => (g r).dχ k x - (g t).dχ k x) 2 volume) (fun _ _ => zero_le)
          (Finset.mem_univ j)).trans (le_add_self.trans le_self_add)

/-- `e^{iχ}ψ` is differentiable in time, in `L²`. -/
private theorem schr_hasDeriv_eta {g : ℝ → Gauge} {t : ℝ}
    (hχ : ∀ᶠ r in 𝓝 t, MemLp (g r).χ 2 volume)
    (hsup : Tendsto (fun r => eLpNorm (fun x => (g r).χ x - (g t).χ x) ⊤ volume) (𝓝 t) (𝓝 0))
    {χ' : Plane → ℝ} (hχ' : MemLp χ' 2 volume)
    (hd : Tendsto (fun r => eLpNorm (fun x => (r - t)⁻¹ * ((g r).χ x - (g t).χ x) - χ' x) 2
      volume) (𝓝[≠] t) (𝓝 0))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun r => eLpNorm (fun x => (r - t)⁻¹ • (schrEta (g r) ψ x - schrEta (g t) ψ x) -
      Complex.I * (χ' x : ℂ) * schrEta (g t) ψ x) 2 volume) (𝓝[≠] t) (𝓝 0) := by
  have hχt := hχ.self_of_nhds
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hs
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set Δ : ℝ → ℝ≥0∞ := fun r => eLpNorm (fun x => (g r).χ x - (g t).χ x) ⊤ volume with hΔ
  set q : ℝ → Plane → ℝ := fun r x => (r - t)⁻¹ * ((g r).χ x - (g t).χ x) - χ' x with hq
  have hΔ0 : Tendsto Δ (𝓝[≠] t) (𝓝 0) := hsup.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r => ENNReal.ofReal C *
      ((Δ r + 1) * eLpNorm (q r) 2 volume + Δ r * eLpNorm χ' 2 volume)) (𝓝[≠] t) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul (hΔ0.add_const 1) (Or.inl (by simp)) hd (Or.inr (by simp))
    have h2 := ENNReal.Tendsto.mul_const (b := eLpNorm χ' 2 volume) hΔ0
      (Or.inr hχ'.eLpNorm_ne_top)
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (h1.add h2)
      (Or.inr ENNReal.ofReal_ne_top)
    simpa [hq] using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hχ.filter_mono nhdsWithin_le_nhds,
    ENNReal.tendsto_nhds_zero.1 hΔ0 1 one_pos] with r hr hr1
  have hδm : MemLp (fun x => (g r).χ x - (g t).χ x) 2 volume := hr.sub hχt
  have hqm : MemLp (q r) 2 volume := (hδm.const_mul _).sub hχ'
  have hΔt : Δ r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
  set D : ℝ := (Δ r).toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hD1 : D ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr1
  have hae : ∀ᵐ x, ‖(g r).χ x - (g t).χ x‖ ≤ D := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => (g r).χ x - (g t).χ x)
      (μ := (volume : Measure Plane))] with x hx
    rw [← eLpNorm_exponent_top hδm.aestronglyMeasurable] at hx
    have h := ENNReal.toReal_mono hΔt hx
    rwa [toReal_eNorm] at h
  set G : Plane → ℝ := ((D + 1) • fun x => ‖q r x‖) + D • fun x => ‖χ' x‖ with hG
  have hstep : eLpNorm (fun x => (r - t)⁻¹ • (schrEta (g r) ψ x - schrEta (g t) ψ x) -
      Complex.I * (χ' x : ℂ) * schrEta (g t) ψ x) 2 volume ≤
      ENNReal.ofReal C * eLpNorm G 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ ?_ 2
    · have m1 := schr_memLp_eta (g r) hψ hs 2
      have m2 := schr_memLp_eta (g t) hψ hs 2
      exact ((m1.sub m2).aestronglyMeasurable.const_smul ((r - t)⁻¹ : ℝ)).sub
        ((aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
          hχ'.aestronglyMeasurable)).mul m2.aestronglyMeasurable)
    filter_upwards [hae] with x hx
    set δ : ℝ := (g r).χ x - (g t).χ x with hδ
    have hGx : G x = (D + 1) * ‖q r x‖ + D * ‖χ' x‖ := by simp [hG]
    have hG0 : 0 ≤ G x := by
      rw [hGx]
      positivity
    have hph : (g r).phase x = (g t).phase x * Complex.exp (Complex.I * (δ : ℂ)) := by
      simp only [Gauge.phase, ← Complex.exp_add, hδ]
      push_cast
      ring_nf
    have e1 : (r - t)⁻¹ • (schrEta (g r) ψ x - schrEta (g t) ψ x) -
        Complex.I * (χ' x : ℂ) * schrEta (g t) ψ x =
        schrEta (g t) ψ x * ((((r - t)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (δ : ℂ)) - 1 - Complex.I * (δ : ℂ)) +
          Complex.I * (q r x : ℂ)) := by
      have hqx : q r x = (r - t)⁻¹ * δ - χ' x := rfl
      simp only [schrEta, hph, Complex.real_smul, hqx]
      push_cast
      ring
    have hexp : ‖Complex.exp (Complex.I * (δ : ℂ)) - 1 - Complex.I * (δ : ℂ)‖ ≤ D * ‖δ‖ := by
      have hn : ‖Complex.I * (δ : ℂ)‖ = ‖δ‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      refine (Complex.norm_exp_sub_one_sub_id_le (hn ▸ hx.trans hD1)).trans ?_
      rw [hn, sq]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hqb : ‖(r - t)⁻¹‖ * ‖δ‖ ≤ ‖q r x‖ + ‖χ' x‖ := by
      rw [← norm_mul]
      have : (r - t)⁻¹ * δ = q r x + χ' x := by simp [hq, hδ]
      rw [this]
      exact norm_add_le _ _
    have h2 : ‖(((r - t)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (δ : ℂ)) - 1 - Complex.I * (δ : ℂ)) +
        Complex.I * (q r x : ℂ)‖ ≤ G x := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, hGx]
      have h3 : ‖(r - t)⁻¹‖ *
          ‖Complex.exp (Complex.I * (δ : ℂ)) - 1 - Complex.I * (δ : ℂ)‖ ≤
          D * (‖q r x‖ + ‖χ' x‖) := by
        refine (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hqb hD0
      linarith
    rw [e1, norm_mul, schr_norm_eta, Real.norm_of_nonneg hG0]
    exact mul_le_mul (hC x) h2 (norm_nonneg _) hC0
  refine hstep.trans (mul_le_mul' le_rfl ?_)
  have m1 : AEStronglyMeasurable (fun x => ‖q r x‖) volume := hqm.aestronglyMeasurable.norm
  have m2 : AEStronglyMeasurable (fun x => ‖χ' x‖) volume := hχ'.aestronglyMeasurable.norm
  refine (eLpNorm_add_le one_le_two).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · rw [eLpNorm_const_smul, eLpNorm_norm _ hqm.aestronglyMeasurable,
      Real.eNorm_of_nonneg (by linarith), ENNReal.ofReal_add hD0 zero_le_one, hD,
      ENNReal.ofReal_toReal hΔt, ENNReal.ofReal_one]
  · rw [eLpNorm_const_smul, eLpNorm_norm _ hχ'.aestronglyMeasurable,
      Real.eNorm_of_nonneg hD0, hD, ENNReal.ofReal_toReal hΔt]

/-- Averages of a function of two variables which is continuous on the diagonal. -/
private theorem schr_average {F : ℝ → ℝ → ℂ} {t : ℝ} {v : ℂ}
    (hF : Tendsto (fun p : ℝ × ℝ => F p.1 p.2) (𝓝 (t, t)) (𝓝 v))
    (hi : ∀ᶠ r in 𝓝 t, IntervalIntegrable (fun s => F s r) volume t r) :
    Tendsto (fun r => (r - t)⁻¹ • ∫ s in t..r, F s r) (𝓝[≠] t) (𝓝 v) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.1 hF (ε / 2) (half_pos hε)
  filter_upwards [hi.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)] with r hint hr hrt
  rw [Metric.mem_ball] at hrt
  have hrt' : r - t ≠ 0 := sub_ne_zero.2 hr
  have hb : ∀ s ∈ uIoc t r, ‖F s r - v‖ ≤ ε / 2 := by
    intro s hs
    have h1 : dist (s, r) (t, t) < δ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ hrt
      rw [Real.dist_eq] at hrt ⊢
      exact (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)).trans_lt hrt
    rw [← dist_eq_norm]
    exact (h h1).le
  have e1 : (r - t)⁻¹ • (∫ s in t..r, F s r) - v =
      (r - t)⁻¹ • ∫ s in t..r, (F s r - v) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_sub, inv_smul_smul₀ hrt']
  rw [dist_eq_norm, e1, norm_smul, norm_inv]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const hb) (by positivity)) ?_
  rw [← Real.norm_eq_abs, mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hrt'), mul_one]
  exact half_lt_self hε

/-- **The Schrödinger equation of (CSS-DT)** for the gauge transformed scalar field: if `(A, φ)`
solves the Schrödinger equation with electric potential `P` and
`∂_tχ = Δχ + ∂^jA_j - P` in `L²`, then `e^{iχ}φ` solves the Schrödinger equation of (CSS-DT). -/
theorem hasDerivAt_gaugeTransform_scalar {lam a b t : ℝ} (ht : t ∈ Ioo a b)
    {X Y : ℝ → FEConfig} {g : ℝ → Gauge} {P : ℝ → Plane → ℝ} {χ' : Plane → ℝ}
    (hX : ContinuousOn X (Ioo a b)) (hP : ∀ s ∈ Ioo a b, MemLp (P s) 2 volume)
    (hPc : ∀ s ∈ Ioo a b, Tendsto (fun r => eLpNorm (fun x => P r x - P s x) 2 volume) (𝓝 s)
      (𝓝 0))
    (heq : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ t ∈ Ioo a b,
      HasDerivAt (fun r => ∫ x, (X r).φ x * (ψ x : ℂ))
        (Complex.I * ((X t).covPair lam ψ + ∫ x, (P t x : ℂ) * (X t).φ x * (ψ x : ℂ))) t)
    (hY : ∀ s ∈ Ioo a b, IsGaugeTransform (g s) (X s) (Y s))
    (hχ : ∀ s ∈ Ioo a b, MemLp (g s).χ 2 volume)
    (hd : ∀ s ∈ Ioo a b, ∀ k, MemLp ((g s).dχ k) 2 volume)
    (hc : Tendsto (fun r => (g r).hTwoDiff (g t)) (𝓝 t) (𝓝 0))
    (hχ' : χ' =ᵐ[volume] fun x =>
      (∑ l, (g t).ddχ l l x) + ((X t).da 0 0 x + (X t).da 1 1 x - P t x))
    (hdt : Tendsto (fun r => eLpNorm (fun x => (r - t)⁻¹ * ((g r).χ x - (g t).χ x) - χ' x) 2
      volume) (𝓝[≠] t) (𝓝 0))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    HasDerivAt (fun r => ∫ x, (Y r).φ x * (ψ x : ℂ))
      (Complex.I * (Y t).schrPair lam ψ) t := by
  have hev : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Plane)
  have hψ0 : ∀ x, x ∉ closedBall (0 : Plane) R → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hR h)
  have hχ'2 : MemLp χ' 2 volume := by
    have h1 : MemLp (fun x => ∑ l, (g t).ddχ l l x) 2 volume :=
      memLp_finsetSum _ fun l _ => (g t).memLp_dd l l
    exact (h1.add ((((X t).memLp_da 0 0).add ((X t).memLp_da 1 1)).sub (hP t ht))).ae_eq hχ'.symm
  obtain ⟨hsup, hηc, hdηc⟩ := schr_continuity (hev.mono hχ) (hev.mono hd) hc hψ hs
  set L : ℝ → ℝ → ℂ := fun s r =>
    (X s).testPair lam (P s) (R + 1) (schrEta (g r) ψ) (schrDeta (g r) ψ) with hL
  -- the right side is continuous on the diagonal
  have hLc : Tendsto (fun p : ℝ × ℝ => L p.1 p.2) (𝓝 (t, t)) (𝓝 (L t t)) := by
    have h1 : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (t, t)) (𝓝 t) := continuous_fst.tendsto _
    have h2 : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 (t, t)) (𝓝 t) := continuous_snd.tendsto _
    have hXt : Tendsto X (𝓝 t) (𝓝 (X t)) := hX.continuousAt hev
    exact tendsto_testPair (hXt.comp h1) ((h1.eventually hev).mono fun p hp => hP _ hp) (hP t ht)
      ((hPc t ht).comp h1) (η := fun p => schrEta (g p.2) ψ)
      (Eventually.of_forall fun p => schr_memLp_eta _ hψ hs ⊤) (schr_memLp_eta _ hψ hs ⊤)
      (hηc.comp h2) (dη := fun p => schrDeta (g p.2) ψ)
      (fun j => (h2.eventually hev).mono fun p hp => schr_memLp_deta (hd _ hp) hψ hs j)
      (fun j => schr_memLp_deta (hd t ht) hψ hs j) (fun j => (hdηc j).comp h2) lam (R + 1)
  have hav := schr_average (F := L) (t := t) hLc (by
    filter_upwards [hev, hev.mono hd] with r hr hdr
    exact ((continuousOn_testPair hX hP hPc (schr_memLp_eta (g r) hψ hs ⊤)
      (schr_memLp_deta hdr hψ hs) lam (R + 1)).mono
      (Set.OrdConnected.uIcc_subset ordConnected_Ioo ht hr)).intervalIntegrable)
  -- the derivative of the second term
  set w : Plane → ℂ := (closedBall (0 : Plane) R).indicator (X t).φ with hw
  have hw2 : MemLp w 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2
      ((X t).memLp_restrict_φ _ (isCompact_closedBall _ _))
  have hu' : MemLp (fun x => Complex.I * (χ' x : ℂ) * schrEta (g t) ψ x) 2 volume := by
    have h3 : MemLp (fun x => Complex.I * (χ' x : ℂ)) 2 volume :=
      (hχ'2.ofReal (K := ℂ)).const_mul Complex.I
    obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hs
    refine (h3.norm.const_mul C).mono' (h3.aestronglyMeasurable.mul
      (schr_memLp_eta (g t) hψ hs 2).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, mul_comm, schr_norm_eta]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have h2 := hasDerivAt_integral_mul_of_tendsto_L2 (t := t) (u := fun r => schrEta (g r) ψ)
    (w := w) (Eventually.of_forall fun r => schr_memLp_eta (g r) hψ hs 2) hu' hw2
    (schr_hasDeriv_eta (hev.mono hχ) hsup hχ'2 hdt hψ hs)
  have hw_eq : ∀ (u : Plane → ℂ), (∀ x, ψ x = 0 → u x = 0) → ∀ x, u x * w x = (X t).φ x * u x := by
    intro u hu x
    by_cases hx : x ∈ closedBall (0 : Plane) R
    · rw [hw, indicator_of_mem hx, mul_comm]
    · simp [hu x (hψ0 x hx)]
  have hη0 : ∀ r x, ψ x = 0 → schrEta (g r) ψ x = 0 := fun r x hx => by simp [schrEta, hx]
  -- the value of the derivative
  have hval : L t t + (∫ x, (χ' x : ℂ) * (X t).φ x * schrEta (g t) ψ x) =
      (Y t).schrPair lam ψ := by
    have hYt := hY t ht
    obtain ⟨hda, -, -, -, hDφ⟩ := hYt.fields
    have hS := (X t).integrable_testSource lam (hP t ht) (R + 1)
    have hD : ∀ j, Integrable (fun x => -((X t).Dφ j x) * schrDeta (g t) ψ j x) := fun j =>
      ((X t).memLp_Dφ j).neg.integrable_mul (schr_memLp_deta (hd t ht) hψ hs j)
    have hSη : Integrable (fun x =>
        (X t).testSource lam (P t) (R + 1) x * schrEta (g t) ψ x) := by
      obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hs
      exact hS.mul_bdd (schr_memLp_eta (g t) hψ hs 2).aestronglyMeasurable
        (Eventually.of_forall fun x => (schr_norm_eta (g t) ψ x).le.trans (hC x))
    have hχi : Integrable (fun x => (χ' x : ℂ) * (X t).φ x * schrEta (g t) ψ x) := by
      have h := (hu'.integrable_mul hw2).const_mul (-Complex.I)
      refine h.congr (Eventually.of_forall fun x => ?_)
      have h1 := hw_eq (fun x => Complex.I * (χ' x : ℂ) * schrEta (g t) ψ x)
        (fun y hy => by simp [hη0 t y hy]) x
      simp only [Pi.mul_apply, h1]
      linear_combination (-(χ' x : ℂ) * (X t).φ x * schrEta (g t) ψ x) * Complex.I_mul_I
    have hsum := integrable_finsetSum Finset.univ fun j _ => hD j
    simp only [hL, FEConfig.testPair]
    have h12 := integral_add (hsum.add hSη) hχi
    simp only [Pi.add_apply] at h12
    rw [← integral_finsetSum _ fun j _ => hD j, ← integral_add hsum hSη, ← h12]
    unfold FEConfig.schrPair
    refine integral_congr_ae ?_
    filter_upwards [hχ', hda 0 0, hda 1 1, hDφ 0, hDφ 1, hYt.a 0, hYt.a 1, hYt.scalar]
      with x h1 h00 h11 hD0 hD1 ha0 ha1 hφ
    have hsrc : (X t).testSource lam (P t) (R + 1) x * schrEta (g t) ψ x =
        (-(Complex.I * ∑ j, ((X t).a j x : ℂ) * (X t).Dφ j x) +
          ((lam / 2 * (1 - ‖(X t).φ x‖ ^ 2) + P t x : ℝ) : ℂ) * (X t).φ x) *
          schrEta (g t) ψ x := by
      by_cases hx : x ∈ closedBall (0 : Plane) (R + 1)
      · rw [FEConfig.testSource, indicator_of_mem hx]
      · have h0 : ψ x = 0 := hψ0 x fun h => hx (closedBall_subset_closedBall (by linarith) h)
        simp [hη0 t x h0]
    have hn : ‖(Y t).φ x‖ = ‖(X t).φ x‖ := by
      rw [hφ, norm_mul, (g t).norm_phase, one_mul]
    rw [hsrc, h1, hn, h00, h11]
    simp only [Fin.sum_univ_two]
    rw [hD0, hD1, ha0, ha1, hφ]
    simp only [schrEta, schrDeta]
    push_cast
    ring
  have hu'w : ∫ x, Complex.I * (χ' x : ℂ) * schrEta (g t) ψ x * w x =
      Complex.I * ∫ x, (χ' x : ℂ) * (X t).φ x * schrEta (g t) ψ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 := hw_eq (fun x => Complex.I * (χ' x : ℂ) * schrEta (g t) ψ x)
      (fun y hy => by simp [hη0 t y hy]) x
    simp only [h1]
    ring
  rw [← hval, mul_add, ← hu'w, hasDerivAt_iff_tendsto_slope]
  have h3 := (hav.const_mul Complex.I).add (hasDerivAt_iff_tendsto_slope.1 h2)
  refine h3.congr' ?_
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with r hr
  have hF : ∀ s ∈ Ioo a b, ∫ x, (Y s).φ x * (ψ x : ℂ) = ∫ x, (X s).φ x * schrEta (g s) ψ x := by
    intro s hs'
    refine integral_congr_ae ?_
    filter_upwards [(hY s hs').scalar] with x hx
    rw [hx, schrEta]
    ring
  have hwv : ∀ s, ∫ x, schrEta (g s) ψ x * w x = ∫ x, (X t).φ x * schrEta (g s) ψ x := fun s =>
    integral_congr_ae (Eventually.of_forall fun x => hw_eq _ (hη0 s) x)
  have hid := integral_sub_eq_integral_testPair (lam := lam) hX hP hPc heq
    (η := schrEta (g r) ψ) (dη := schrDeta (g r) ψ) (R := R)
    (M := (hψ.continuous.bounded_above_of_compact_support hs).choose)
    (fun x => (schr_norm_eta _ _ _).le.trans
      ((hψ.continuous.bounded_above_of_compact_support hs).choose_spec x))
    (fun x hx => hη0 r x (hψ0 x hx)) (schr_weak (g r) hψ hs)
    (schr_memLp_deta (hd r hr) hψ hs) hr ht
  simp only [slope_def_module, hF r hr, hF t ht, hwv, Complex.real_smul]
  rw [show ∫ s in t..r, L s r = ∫ s in t..r, (X s).testPair lam (P s) (R + 1)
    (schrEta (g r) ψ) (schrDeta (g r) ψ) from rfl]
  linear_combination -(((r - t)⁻¹ : ℝ) : ℂ) * hid

end Magnetic
