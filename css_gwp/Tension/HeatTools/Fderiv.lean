module

public import css_gwp.Magnetic.HeatPropagator
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# The heat propagator applied to a derivative

`‖e^{σΔ} ∂_j Q‖₂ ≤ C σ^{-1} ‖Q‖₁`, by moving the derivative onto the propagator.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `‖e^{σΔ} ∂_v Q‖_{L²} ≲ σ^{-1} ‖Q‖_{L¹}`. -/
theorem eLpNorm_heat_fderiv_le : ∃ C : ℝ≥0, ∀ (σ : ℝ) (Q : Plane → ℂ) (j : Fin 2), 0 < σ →
    ContDiff ℝ 1 Q → MemLp Q 1 volume → MemLp (fun x => fderiv ℝ Q x (e j)) 1 volume →
    eLpNorm (heat σ fun x => fderiv ℝ Q x (e j)) 2 volume ≤
      C * ENNReal.ofReal σ⁻¹ * eLpNorm Q 1 volume := by
  obtain ⟨C, hC⟩ := heat_smoothing 1
  refine ⟨C, fun σ Q j hσ hQ hQ1 hdQ => ?_⟩
  have hw : HasWeakPartial j Q (fun x => fderiv ℝ Q x (e j)) :=
    hasWeakPartial_iff.2 (hasWeakDeriv_of_contDiffOn isOpen_univ hQ.contDiffOn (e j))
  have he : (heat σ fun x => fderiv ℝ Q x (e j)) = fun x => fderiv ℝ (heat σ Q) x (e j) :=
    funext fun x => (Heat.fderiv_heat_of_hasWeakPartial (Heat.heatAdm_of_memLp le_rfl hQ1)
      (Heat.heatAdm_of_memLp le_rfl hdQ) hw hσ x).symm
  have h := hC 2 1 Q σ le_rfl one_le_two hQ1 hσ
  have h1 : ((1 : ℝ≥0∞)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal + ((1 : ℕ) : ℝ) / 2 = 1 := by
    norm_num
  rw [h1, Real.rpow_one] at h
  have h2 : eLpNorm (heat σ fun x => fderiv ℝ Q x (e j)) 2 volume ≤ gradNorm 1 2 (heat σ Q) := by
    rw [he]
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (a := fun _ : Fin 1 => j) (fun _ _ => zero_le)
      (Finset.mem_univ (fun _ : Fin 1 => j)))
    simp [iterD]
  have h3 : ENNReal.ofReal σ⁻¹ * ENNReal.ofReal σ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), inv_mul_cancel₀ hσ.ne', ENNReal.ofReal_one]
  calc eLpNorm (heat σ fun x => fderiv ℝ Q x (e j)) 2 volume
      = ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal σ *
          eLpNorm (heat σ fun x => fderiv ℝ Q x (e j)) 2 volume) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ ENNReal.ofReal σ⁻¹ * (C * eLpNorm Q 1 volume) := by
        exact mul_le_mul_right ((mul_le_mul_right h2 _).trans h) _
    _ = _ := by ring

end Magnetic
