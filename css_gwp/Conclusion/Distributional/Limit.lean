module

public import css_gwp.Conclusion.Defs
public import css_gwp.Conclusion.Distributional.Defs
import css_gwp.Conclusion.Basic
import css_gwp.Conclusion.CaloricTemporal
import css_gwp.Conclusion.Limit.Pairings
import css_gwp.Conclusion.Distributional.Smooth
import css_gwp.Conclusion.Distributional.Limit.Pairings
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import css_gwp.Conclusion.LimitSolution

/-!
# Section 11: finite-energy solutions in caloric-temporal gauge satisfy the reduced equations

A uniform limit in `dist_𝔈` of smooth solutions of (dP-CSS) in caloric-temporal gauge, with
uniformly bounded Gauss tension fields, satisfies `IsReducedCT`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- A finite-energy solution of (CSS) in caloric-temporal gauge, the uniform limit of smooth ones,
satisfies the equations of `IsReducedCT`. Section 11. -/
theorem IsLimitCT.isReducedCT {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {X : ℝ → FEConfig} (h : IsLimitCT lam T S X) : IsReducedCT lam S (Icc 0 T) X := by
  have hc := (h.conserved hlam hT hS).1
  obtain ⟨-, A, φ, Z, h1, -, h3⟩ := h
  have hZ := fun n => (h1 n).isReducedCT hT hS
  have hY : ∀ x ∈ Icc 0 T, Tendsto (fun t => distE (X t) (X x)) (𝓝[Icc 0 T] x) (𝓝 0) := by
    intro x hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 (hc x hx)) (fun _ => zero_le) fun t => distE_le_edist _ _
  refine ⟨hc, fun ψ hψ hψc t ht => ?_, fun j ψ hψ hψc t ht => ?_⟩
  · have hΨ : ∀ {ι : Type} {l : Filter ι} {Z : ι → FEConfig} {W : FEConfig},
        Tendsto (fun i => distE (Z i) W) l (𝓝 0) →
        Tendsto (fun i => Complex.I * ((Z i).covPair lam ψ +
            ∫ x, ((Z i).elecPot S 0 x : ℂ) * (Z i).φ x * (ψ x : ℂ))) l
          (𝓝 (Complex.I * (W.covPair lam ψ +
            ∫ x, (W.elecPot S 0 x : ℂ) * W.φ x * (ψ x : ℂ)))) := fun hX =>
      ((tendsto_distE_covPair hX lam hψ hψc).add
        (tendsto_distE_elecPot_φ hS hX hψ.continuous hψc)).const_mul _
    exact hasDerivAt_of_tendsto_distE (V := ℂ) (Z := fun n t => Z n t 0) hY h3
      (Φ := fun W => ∫ x, W.φ x * (ψ x : ℂ))
      (Ψ := fun W => Complex.I * (W.covPair lam ψ +
        ∫ x, (W.elecPot S 0 x : ℂ) * W.φ x * (ψ x : ℂ)))
      (fun hX => tendsto_distE_integral_φ hX hψ.continuous hψc) hΨ hΨ
      (fun n t ht => (hZ n).schrodinger ψ hψ hψc t ht) ht
  · have hreal : ∀ (f : ℝ → ℝ) (f' x : ℝ), HasDerivAt (fun s => (f s : ℂ)) (f' : ℂ) x →
        HasDerivAt f f' x := by
      intro f f' x hf
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
      simpa [Function.comp_def] using this
    have hdψ : Continuous fun x => fderiv ℝ ψ x (e j) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hΨ : ∀ {ι : Type} {l : Filter ι} {Z : ι → FEConfig} {W : FEConfig},
        Tendsto (fun i => distE (Z i) W) l (𝓝 0) →
        Tendsto (fun i => ((((∫ x, (Z i).elecField j x * ψ x) -
            ∫ x, (Z i).elecPot S 0 x * fderiv ℝ ψ x (e j)) : ℝ) : ℂ)) l
          (𝓝 ((((∫ x, W.elecField j x * ψ x) -
            ∫ x, W.elecPot S 0 x * fderiv ℝ ψ x (e j)) : ℝ) : ℂ)) := fun hX =>
      ((tendsto_distE_elecField_weight hX j hψ.continuous hψc).sub
        (tendsto_distE_elecPot_weight hS hX hdψ (hψc.fderiv_apply ℝ (e j)))).ofReal
    refine hreal _ _ _ (hasDerivAt_of_tendsto_distE (V := ℂ) (Z := fun n t => Z n t 0) hY h3
      (Φ := fun W => ((∫ x, W.a j x * ψ x : ℝ) : ℂ))
      (Ψ := fun W => ((((∫ x, W.elecField j x * ψ x) -
        ∫ x, W.elecPot S 0 x * fderiv ℝ ψ x (e j)) : ℝ) : ℂ))
      (fun hX => (tendsto_distE_integral_a hX hψ.continuous hψc j).ofReal) hΨ hΨ
      (fun n t ht => ((hZ n).ampere j ψ hψ hψc t ht).ofReal_comp) ht)

end Magnetic
