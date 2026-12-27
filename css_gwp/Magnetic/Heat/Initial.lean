module

public import css_gwp.Magnetic.Heat.Smoothing
public import css_gwp.Magnetic.Analysis.SobolevScalar.Complex
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# `e^{sΔ} f → f` in `L²(ℝ²)` as `s → 0⁺`

Strong continuity at `0` of the heat propagator in `L²`: first for continuous compactly supported
functions, by expanding the square and using that `e^{sΔ}` is a contraction, then by density.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate

namespace Magnetic.Heat

private lemma tendsto_heat_sub_of_hasCompactSupport {g : Plane → ℂ} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    Tendsto (fun s : ℝ => eLpNorm (heat s g - g) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hg
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hg2 : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hc
  have hgm := hg2.aestronglyMeasurable
  have hbound : ∀ s : ℝ, 0 < s → ∀ x, ‖heat s g x‖ ≤ K := by
    intro s hs x
    have h1 := eNorm_le_eLpNorm_top (continuous_heat (heatAdm_of_memLp one_le_two hg2) hs) x
    have h2 := eLpNorm_heat_le_self (F := ℂ) hgm hs (p := ⊤) le_top
    have h3 : eLpNorm g ⊤ volume ≤ ENNReal.ofReal K := by
      rw [eLpNorm_exponent_top hgm]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hK)
    have h4 := h1.trans (h2.trans h3)
    rw [← ofReal_norm] at h4
    exact (ENNReal.ofReal_le_ofReal_iff hK0).1 h4
  -- the cross term
  have hcross : Tendsto (fun s : ℝ => ∫ x, (heat s g x * conj (g x)).re) (𝓝[>] 0)
      (𝓝 (∫ x, ‖g x‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => K * ‖g x‖) ?_ ?_
      ((hg2.integrable_norm_pow two_ne_zero |> fun _ =>
        (hg.integrable_of_hasCompactSupport hc).norm.const_mul K)) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (Complex.continuous_re.comp ((continuous_heat (heatAdm_of_memLp one_le_two hg2)
        hs).mul (Complex.continuous_conj.comp hg))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine Eventually.of_forall fun x => (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hbound s hs x) (norm_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      have h := (SobolevScalar.tendsto_heat_zero hg hK x).mul_const (conj (g x))
      have h' := (Complex.continuous_re.tendsto _).comp h
      rwa [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] at h'
  set G : ℝ := ∫ x, ‖g x‖ ^ 2 with hG
  have hmaj : Tendsto (fun s : ℝ => 2 * G - 2 * ∫ x, (heat s g x * conj (g x)).re) (𝓝[>] 0)
      (𝓝 0) := by
    have := (hcross.const_mul 2).const_sub (2 * G)
    rwa [sub_self] at this
  have hle : ∀ᶠ s : ℝ in 𝓝[>] 0, ∫ x, ‖heat s g x - g x‖ ^ 2 ≤
      2 * G - 2 * ∫ x, (heat s g x * conj (g x)).re := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hh : MemLp (heat s g) 2 volume := memLp_heat hs one_le_two le_rfl hg2
    have hh2 : Integrable (fun x => ‖heat s g x‖ ^ 2) volume := hh.integrable_norm_pow two_ne_zero
    have hg2' : Integrable (fun x => ‖g x‖ ^ 2) volume := hg2.integrable_norm_pow two_ne_zero
    have hcr : Integrable (fun x => (heat s g x * conj (g x)).re) volume :=
      (MemLp.integrable_mul (p := 2) (q := 2) hh hg2.star).re
    have hsq : ∫ x, ‖heat s g x‖ ^ 2 ≤ G := by
      have h := eLpNorm_heat_le_self (F := ℂ) hgm hs (p := 2) one_le_two
      rw [hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
        hg2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      exact (Real.rpow_le_rpow_iff (integral_nonneg fun _ => by positivity)
        (integral_nonneg fun _ => by positivity) (by norm_num)).1 h
    have hexp : ∀ x, ‖heat s g x - g x‖ ^ 2 =
        ‖heat s g x‖ ^ 2 + ‖g x‖ ^ 2 - 2 * (heat s g x * conj (g x)).re := by
      intro x
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
    rw [integral_congr_ae (Eventually.of_forall hexp),
      integral_sub (show Integrable (fun x => ‖heat s g x‖ ^ 2 + ‖g x‖ ^ 2) volume from hh2.add hg2')
        (hcr.const_mul 2), integral_add hh2 hg2', integral_const_mul]
    linarith
  have hsqlim : Tendsto (fun s : ℝ => ∫ x, ‖heat s g x - g x‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun s => integral_nonneg fun _ => by positivity) hle hmaj
  have hlim : Tendsto (fun s : ℝ => ENNReal.ofReal
      ((∫ x, ‖heat s g x - g x‖ ^ 2) ^ (2⁻¹ : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hsqlim.rpow_const (p := (2⁻¹ : ℝ)) (Or.inr (by norm_num)))
    rwa [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hh : MemLp (heat s g) 2 volume := memLp_heat hs one_le_two le_rfl hg2
  rw [(hh.sub hg2).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply]

/-- **Strong continuity of the heat flow at `0` in `L²`**: `‖e^{sΔ} f - f‖₂ → 0` as `s → 0⁺`. -/
theorem tendsto_eLpNorm_heat_sub {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    Tendsto (fun s : ℝ => eLpNorm (heat s f - f) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top).ne'
  obtain ⟨g, hgc, hfg, hg, hg2⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top h3
  have h := ENNReal.tendsto_nhds_zero.1 (tendsto_heat_sub_of_hasCompactSupport hg hgc) (ε / 3)
    (pos_iff_ne_zero.2 h3)
  filter_upwards [h, self_mem_nhdsWithin] with s hs hs0
  have hfgm : MemLp (f - g) 2 volume := hf.sub hg2
  have hadm : HeatAdm f := heatAdm_of_memLp one_le_two hf
  have hadmg : HeatAdm g := heatAdm_of_memLp one_le_two hg2
  have hsplit : heat s f - f = heat s (f - g) + ((heat s g - g) + (g - f)) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, heat_sub hadm hadmg hs0]
    ring
  have m1 : AEStronglyMeasurable (heat s (f - g)) volume :=
    (memLp_heat hs0 one_le_two le_rfl hfgm).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (heat s g - g) volume :=
    ((memLp_heat hs0 one_le_two le_rfl hg2).sub hg2).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (g - f) volume := (hg2.sub hf).aestronglyMeasurable
  calc eLpNorm (heat s f - f) 2 volume
      ≤ eLpNorm (heat s (f - g)) 2 volume +
          (eLpNorm (heat s g - g) 2 volume + eLpNorm (g - f) 2 volume) := by
        rw [hsplit]
        exact (eLpNorm_add_le one_le_two).trans
          (add_le_add le_rfl (eLpNorm_add_le one_le_two))
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
        refine add_le_add ((eLpNorm_heat_le_self (F := ℂ) hfgm.aestronglyMeasurable hs0
          one_le_two).trans hfg) (add_le_add hs ?_)
        rwa [eLpNorm_sub_comm]
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

end Magnetic.Heat
