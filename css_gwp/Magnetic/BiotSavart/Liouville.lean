module

public import css_gwp.Magnetic.Helmholtz

/-!
# Liouville theorem for sums of `L^p` functions, and fields with vanishing divergence and curl

A weakly harmonic function on `ℝ²` which is a sum of three functions in `L^{p_i}`, `1 ≤ p_i < ∞`,
vanishes. Consequently a divergence free and curl free field whose components are such sums
vanishes.
-/

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ENNReal ContDiff Convolution Pointwise

public section

namespace Magnetic

private instance : (cocompact Plane).IsCountablyGenerated := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  infer_instance

/-- **Liouville** for sums: a weakly harmonic function on `ℝ²` which is a sum of three functions
in `L^{p_i}`, `1 ≤ p_i < ∞`, vanishes a.e. -/
theorem ae_eq_zero_of_weakly_harmonic_add {p₁ p₂ p₃ : ℝ≥0∞} (h11 : 1 ≤ p₁) (h1t : p₁ ≠ ⊤)
    (h21 : 1 ≤ p₂) (h2t : p₂ ≠ ⊤) (h31 : 1 ≤ p₃) (h3t : p₃ ≠ ⊤) {h h₁ h₂ h₃ : Plane → ℝ}
    (m1 : MemLp h₁ p₁ volume) (m2 : MemLp h₂ p₂ volume) (m3 : MemLp h₃ p₃ volume)
    (heq : h =ᵐ[volume] fun x => h₁ x + h₂ x + h₃ x)
    (hΔ : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ x, h x * lap e ψ x = 0) :
    h =ᵐ[volume] 0 := by
  have l1 := m1.locallyIntegrable h11
  have l2 := m2.locallyIntegrable h21
  have l3 := m3.locallyIntegrable h31
  set k : Plane → ℝ := fun x => h₁ x + h₂ x + h₃ x with hk
  have hkl : LocallyIntegrable k volume := (l1.add l2).add l3
  have hΔk : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, k x * lap e ψ x = 0 := by
    intro ψ hψ hψc
    rw [← hΔ ψ hψ hψc]
    refine integral_congr_ae ?_
    filter_upwards [heq] with x hx
    rw [hx]
  refine heq.trans (ae_eq_zero_of_integral_contDiff_smul_eq_zero hkl fun g hg hgc => ?_)
  set φ : Plane → ℝ := fun t => g (-t) with hφdef
  have hφ : ContDiff ℝ ∞ φ := hg.comp contDiff_neg
  have hc : HasCompactSupport φ := hgc.comp_homeomorph (Homeomorph.neg Plane)
  set u := φ ⋆[mul ℝ ℝ, volume] k with hu_def
  have hucont : Continuous u := hc.continuous_convolution_left (mul ℝ ℝ) hφ.continuous hkl
  have hsum : ∀ x, u x = (φ ⋆[mul ℝ ℝ, volume] h₁) x + (φ ⋆[mul ℝ ℝ, volume] h₂) x
      + (φ ⋆[mul ℝ ℝ, volume] h₃) x := by
    intro x
    have i : ∀ f : Plane → ℝ, LocallyIntegrable f volume →
        Integrable fun t => φ t * f (x - t) := fun f hf =>
      hc.convolutionExists_left (mul ℝ ℝ) hφ.continuous hf x
    simp only [hu_def, convolution_def, mul_apply', hk, mul_add]
    have a := integral_add ((i _ l1).add (i _ l2)) (i _ l3)
    have b := integral_add (i _ l1) (i _ l2)
    simp only [Pi.add_apply] at a
    rw [a, b]
  obtain ⟨⟨M1, b1⟩, t1⟩ := conv_bounded_tendsto_of_memLp hφ hc h11 h1t m1
  obtain ⟨⟨M2, b2⟩, t2⟩ := conv_bounded_tendsto_of_memLp hφ hc h21 h2t m2
  obtain ⟨⟨M3, b3⟩, t3⟩ := conv_bounded_tendsto_of_memLp hφ hc h31 h3t m3
  have hM : ∀ x, |u x| ≤ M1 + M2 + M3 := fun x => by
    rw [hsum]
    exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (b1 x) (b2 x)) (b3 x))
  have hinf : Tendsto u (cocompact Plane) (𝓝 0) := by
    have := (t1.add t2).add t3
    simp only [add_zero] at this
    exact this.congr fun x => (hsum x).symm
  have hu0 : u 0 = 0 := eq_zero_of_weakly_harmonic_of_tendsto hucont hM hinf
    (fun ψ hψ hψc => integral_conv_mul_lap_eq_zero hφ hc hkl hΔk hψ hψc) 0
  rw [hu_def, convolution_def] at hu0
  simp only [mul_apply', zero_sub, hφdef] at hu0
  have := integral_neg_eq_self (fun t => g t * k t) (volume : Measure Plane)
  simp only [smul_eq_mul]
  rw [← this, ← hu0]

end Magnetic
