module

public import TauCeti.Analysis.PDE.Schrodinger.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The Schrödinger group on Schwartz functions

Helpers for Duhamel's formula (Section 8, Lemma 8.3): the propagator `S(t)` of Tau Ceti maps
Schwartz functions to Schwartz functions, commutes with `Δ`, and `t ↦ S(t) φ` is differentiable
in `L²` with derivative `S(t) (i Δ φ)`. Also strong continuity along a moving argument.
-/

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal SchwartzMap Laplacian FourierTransform

public section

namespace Magnetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Schrödinger symbol has temperate growth. -/
private theorem duhamel_temperate (t : ℝ) :
    (TauCeti.phaseSymbol (TauCeti.laplacianSymbol (E := E)) t).HasTemperateGrowth := by
  have h : TauCeti.phaseSymbol (TauCeti.laplacianSymbol (E := E)) t =
      fun ξ ↦ Complex.exp (((t * -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) := by
    ext ξ
    rw [TauCeti.phaseSymbol_apply, TauCeti.laplacianSymbol_apply]
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

/-- `S(t) φ` as a Schwartz function. -/
@[expose] noncomputable def duhamelSchwartz (t : ℝ) (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (TauCeti.phaseSymbol (TauCeti.laplacianSymbol (E := E)) t) φ

/-- The propagator on a Schwartz function is `duhamelSchwartz`. -/
theorem duhamel_propagator_toLp (t : ℝ) (φ : 𝓢(E, ℂ)) :
    TauCeti.schrodingerPropagator ℂ t (φ.toLp 2 (volume : Measure E)) =
      (duhamelSchwartz t φ).toLp 2 (volume : Measure E) := by
  rw [TauCeti.schrodingerPropagator_def, TauCeti.phasePropagator_def]
  exact SchwartzMap.toLp_fourierMultiplierCLM_eq (duhamel_temperate t)
    (TauCeti.memLp_phaseSymbol _ t) φ

/-- The Fourier transform of `S(t) φ`. -/
private theorem duhamel_fourier_apply (t : ℝ) (φ : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (duhamelSchwartz t φ) ξ =
      TauCeti.phaseSymbol (TauCeti.laplacianSymbol (E := E)) t ξ * 𝓕 φ ξ := by
  rw [duhamelSchwartz, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (duhamel_temperate t), smul_eq_mul]

/-- The Fourier transform of `Δ φ`. -/
private theorem duhamel_fourier_laplacian (φ : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (Δ φ) ξ = (TauCeti.laplacianSymbol ξ : ℂ) * 𝓕 φ ξ := by
  have h : (fun x : E => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply h, TauCeti.laplacianSymbol_apply,
    Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- The `L²` Fourier transform of a Schwartz function, pointwise a.e. -/
private theorem duhamel_fourier_toLp (φ : 𝓢(E, ℂ)) :
    (𝓕 (φ.toLp 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      ⇑(𝓕 φ : 𝓢(E, ℂ)) := by
  rw [SchwartzMap.toLp_fourier_eq]
  exact (𝓕 φ : 𝓢(E, ℂ)).coeFn_toLp two_ne_zero

/-- `Δ` commutes with `S(t)`. -/
theorem duhamel_laplacian_toLp (t : ℝ) (φ : 𝓢(E, ℂ)) :
    (Δ (duhamelSchwartz t φ)).toLp 2 (volume : Measure E) =
      TauCeti.schrodingerPropagator ℂ t ((Δ φ).toLp 2 (volume : Measure E)) := by
  rw [duhamel_propagator_toLp]
  congr 1
  apply (FourierTransform.fourierCLE ℂ 𝓢(E, ℂ)).injective
  ext ξ
  simp only [FourierTransform.fourierCLE_apply, duhamel_fourier_laplacian,
    duhamel_fourier_apply]
  ring

/-- Second order Taylor bound for `exp(iθ)`. -/
private theorem duhamel_exp_bound (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I‖ ≤ 2 * θ ^ 2 := by
  have hn : ‖(θ : ℂ) * I‖ = |θ| := by simp
  have hsq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
  rcases le_or_gt |θ| 1 with h | h
  · have := Complex.norm_exp_sub_one_sub_id_le (x := (θ : ℂ) * I) (hn.le.trans h)
    rw [hn, hsq] at this
    nlinarith only [this, sq_nonneg θ]
  · have h1 : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
      rw [mul_comm]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    refine (norm_sub_le _ _).trans ?_
    rw [hn]
    nlinarith only [h1, h, hsq]

/-- Quadratic bound for the remainder of `S(h) φ` at `h = 0`. -/
private theorem duhamel_remainder (φ : 𝓢(E, ℂ)) (h : ℝ) :
    ‖TauCeti.schrodingerPropagator ℂ h (φ.toLp 2 (volume : Measure E)) -
        φ.toLp 2 (volume : Measure E) - (h : ℂ) • I • (Δ φ).toLp 2 (volume : Measure E)‖ ≤
      2 * h ^ 2 * ‖(Δ (Δ φ)).toLp 2 (volume : Measure E)‖ := by
  set r := TauCeti.schrodingerPropagator ℂ h (φ.toLp 2 (volume : Measure E)) -
    φ.toLp 2 (volume : Measure E) - (h : ℂ) • I • (Δ φ).toLp 2 (volume : Measure E) with hr
  set q := (Δ (Δ φ)).toLp 2 (volume : Measure E) with hq
  suffices H : ‖(𝓕 r : Lp ℂ 2 (volume : Measure E))‖ ≤
      2 * h ^ 2 * ‖(𝓕 q : Lp ℂ 2 (volume : Measure E))‖ by
    rwa [Lp.norm_fourier_eq, Lp.norm_fourier_eq] at H
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  have hF : (𝓕 r : Lp ℂ 2 (volume : Measure E)) =
      𝓕 (TauCeti.schrodingerPropagator ℂ h (φ.toLp 2 (volume : Measure E))) -
        𝓕 (φ.toLp 2 (volume : Measure E)) -
        (h : ℂ) • I • 𝓕 ((Δ φ).toLp 2 (volume : Measure E)) := by
    have := map_sub (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure E)))
    simp only [FourierTransform.fourierCLM_apply] at this
    rw [hr, this, this, FourierTransform.fourier_smul, FourierTransform.fourier_smul]
  rw [hF, duhamel_propagator_toLp]
  set a : Lp ℂ 2 (volume : Measure E) := 𝓕 ((duhamelSchwartz h φ).toLp 2 (volume : Measure E))
  set b : Lp ℂ 2 (volume : Measure E) := 𝓕 (φ.toLp 2 (volume : Measure E))
  set c : Lp ℂ 2 (volume : Measure E) := 𝓕 ((Δ φ).toLp 2 (volume : Measure E))
  rw [hq]
  filter_upwards [Lp.coeFn_sub (a - b) ((h : ℂ) • I • c), Lp.coeFn_sub a b,
    Lp.coeFn_smul (h : ℂ) (I • c), Lp.coeFn_smul I c,
    duhamel_fourier_toLp (duhamelSchwartz h φ), duhamel_fourier_toLp φ,
    duhamel_fourier_toLp (Δ φ), duhamel_fourier_toLp (Δ (Δ φ))] with ξ h1 h2 h3 h4 h5 h6 h7 h8
  replace h5 : a ξ = 𝓕 (duhamelSchwartz h φ) ξ := h5
  replace h6 : b ξ = 𝓕 φ ξ := h6
  replace h7 : c ξ = 𝓕 (Δ φ) ξ := h7
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    duhamel_fourier_apply, duhamel_fourier_laplacian, TauCeti.phaseSymbol_apply]
  set ω := TauCeti.laplacianSymbol ξ
  set z := 𝓕 φ ξ
  have hz : Complex.exp (((h * ω : ℝ) : ℂ) * I) * z - z - (h : ℂ) * (I * ((ω : ℂ) * z)) =
      (Complex.exp (((h * ω : ℝ) : ℂ) * I) - 1 - ((h * ω : ℝ) : ℂ) * I) * z := by
    push_cast
    ring
  rw [hz, norm_mul]
  refine (mul_le_mul_of_nonneg_right (duhamel_exp_bound (h * ω)) (norm_nonneg z)).trans
    (le_of_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc |ω|, abs_mul_abs_self]
  ring

/-- `t ↦ S(t) φ` is differentiable in `L²` with derivative `i S(t) Δ φ`. -/
theorem duhamel_hasDerivAt (φ : 𝓢(E, ℂ)) (s : ℝ) :
    HasDerivAt (fun t => TauCeti.schrodingerPropagator ℂ t (φ.toLp 2 (volume : Measure E)))
      (I • TauCeti.schrodingerPropagator ℂ s ((Δ φ).toLp 2 (volume : Measure E))) s := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hb : (fun h : ℝ => TauCeti.schrodingerPropagator ℂ (s + h) (φ.toLp 2 (volume : Measure E)) -
      TauCeti.schrodingerPropagator ℂ s (φ.toLp 2 (volume : Measure E)) -
        h • I • TauCeti.schrodingerPropagator ℂ s ((Δ φ).toLp 2 (volume : Measure E)))
      =O[𝓝 0] fun h : ℝ => h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (2 * ‖(Δ (Δ φ)).toLp 2 (volume : Measure E)‖)
      (Eventually.of_forall fun h => ?_)
    have e1 : TauCeti.schrodingerPropagator ℂ (s + h) (φ.toLp 2 (volume : Measure E)) -
        TauCeti.schrodingerPropagator ℂ s (φ.toLp 2 (volume : Measure E)) -
          h • I • TauCeti.schrodingerPropagator ℂ s ((Δ φ).toLp 2 (volume : Measure E)) =
        TauCeti.schrodingerPropagator ℂ s
          (TauCeti.schrodingerPropagator ℂ h (φ.toLp 2 (volume : Measure E)) -
            φ.toLp 2 (volume : Measure E) - (h : ℂ) • I • (Δ φ).toLp 2 (volume : Measure E)) := by
      simp only [map_sub, Complex.coe_smul, ContinuousLinearMap.map_smul_of_tower,
        map_smul]
      rw [TauCeti.schrodingerPropagator_def, TauCeti.schrodingerPropagator_def,
        TauCeti.schrodingerPropagator_def, TauCeti.phasePropagator_add_apply]
    rw [e1, TauCeti.schrodingerPropagator_def s, TauCeti.norm_phasePropagator_apply,
      Real.norm_of_nonneg (sq_nonneg h)]
    exact (duhamel_remainder φ h).trans (le_of_eq (by ring))
  exact hb.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)

/-- Strong continuity along a continuously moving argument. -/
theorem duhamel_continuousOn {a : ℝ → ℝ} (ha : Continuous a) {x : ℝ → Lp ℂ 2 (volume : Measure E)}
    {K : Set ℝ} (hx : ContinuousOn x K) :
    ContinuousOn (fun r => TauCeti.schrodingerPropagator ℂ (a r) (x r)) K := by
  intro r hr
  have h1 : Tendsto (fun r' => TauCeti.schrodingerPropagator ℂ (a r') (x r)) (𝓝[K] r)
      (𝓝 (TauCeti.schrodingerPropagator ℂ (a r) (x r))) :=
    (((TauCeti.continuous_phasePropagator_apply TauCeti.laplacianSymbol (x r)).comp ha).tendsto
      r).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun r' => TauCeti.schrodingerPropagator ℂ (a r') (x r' - x r))
      (𝓝[K] r) (𝓝 0) := by
    refine squeeze_zero_norm (fun r' => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 (hx r hr))
    rw [TauCeti.schrodingerPropagator_def, TauCeti.norm_phasePropagator_apply]
  have h := h2.add h1
  rw [zero_add] at h
  refine h.congr fun r' => ?_
  rw [map_sub, sub_add_cancel]

end Magnetic
