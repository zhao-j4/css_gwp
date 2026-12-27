module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify
import css_gwp.Magnetic.Analysis.SobolevScalar.Complex

/-!
# Scalar Sobolev inequalities on `ℝ²`

For `u : ℝ² → ℝ` with weak derivatives `g_j = ∂_j u`, in `ℝ≥0∞`-valued form:

* `gn_scalar`: the Gagliardo–Nirenberg inequality in `H¹(ℝ²)`;
* `sobolev_scalar_Linfty`: the embedding `W^{1,4}(ℝ²) ⊂ L^∞`, in multiplicative form;
* `sobolev_scalar_W11`: the embedding `W^{1,1}(ℝ²) ⊂ L²`.

The versions for complex `u` are `SobolevScalar.gn_complex`, `SobolevScalar.sobolev_complex_Linfty`
and `SobolevScalar.sobolev_complex_W11` in `css_gwp.Magnetic.Analysis.SobolevScalar.Complex`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open Magnetic.SobolevScalar

namespace Magnetic

/-- **Gagliardo–Nirenberg inequality** for real scalars: for `2 ≤ p < ∞` and `u ∈ H¹(ℝ²)` with
weak derivatives `g_j = ∂_j u`, `‖u‖_p ≤ C ‖u‖₂^{2/p} (∑_j ‖g_j‖₂)^{1-2/p}`. -/
theorem gn_scalar {p : ℝ} (hp : 2 ≤ p) : ∃ C : ℝ≥0, ∀ (u : Plane → ℝ) (g : Fin 2 → Plane → ℝ),
    MemLp u 2 volume → (∀ j, HasWeakDeriv univ (e j) u (g j)) → (∀ j, MemLp (g j) 2 volume) →
      eLpNorm u (ENNReal.ofReal p) volume ≤
        C * eLpNorm u 2 volume ^ (2 / p) * (∑ j, eLpNorm (g j) 2 volume) ^ (1 - 2 / p) := by
  obtain ⟨C, hC⟩ := gn_complex hp
  refine ⟨C, fun u g hu hw hg => ?_⟩
  have h := hC (fun x => (u x : ℂ)) (fun j x => (g j x : ℂ)) (memLp_complex_ofReal hu)
    (fun j => hasWeakPartial_complex_ofReal (hw j)) (fun j => memLp_complex_ofReal (hg j))
  simpa only [eLpNorm_complex_ofReal hu.aestronglyMeasurable,
    eLpNorm_complex_ofReal (hg _).aestronglyMeasurable] using h

/-- **Sobolev inequality** `W^{1,4}(ℝ²) ⊂ L^∞` for real scalars, in multiplicative form:
`‖u‖_∞ ≤ C ‖u‖₄^{1/2} (∑_j ‖g_j‖₄)^{1/2}` if `g_j = ∂_j u` weakly. -/
theorem sobolev_scalar_Linfty : ∃ C : ℝ≥0, ∀ (u : Plane → ℝ) (g : Fin 2 → Plane → ℝ),
    MemLp u 4 volume → (∀ j, HasWeakDeriv univ (e j) u (g j)) → (∀ j, MemLp (g j) 4 volume) →
      eLpNorm u ⊤ volume ≤
        C * eLpNorm u 4 volume ^ (1 / 2 : ℝ) * (∑ j, eLpNorm (g j) 4 volume) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := sobolev_complex_Linfty
  refine ⟨C, fun u g hu hw hg => ?_⟩
  have h := hC (fun x => (u x : ℂ)) (fun j x => (g j x : ℂ)) (memLp_complex_ofReal hu)
    (fun j => hasWeakPartial_complex_ofReal (hw j)) (fun j => memLp_complex_ofReal (hg j))
  simpa only [eLpNorm_complex_ofReal hu.aestronglyMeasurable,
    eLpNorm_complex_ofReal (hg _).aestronglyMeasurable] using h

/-- **Sobolev inequality** `W^{1,1}(ℝ²) ⊂ L²` for real scalars: `‖u‖₂ ≤ C ∑_j ‖g_j‖₁` if
`u, g_j ∈ L¹` and `g_j = ∂_j u` weakly. -/
theorem sobolev_scalar_W11 : ∃ C : ℝ≥0, ∀ (u : Plane → ℝ) (g : Fin 2 → Plane → ℝ),
    Integrable u → (∀ j, HasWeakDeriv univ (e j) u (g j)) → (∀ j, Integrable (g j)) →
      eLpNorm u 2 volume ≤ C * ∑ j, eLpNorm (g j) 1 volume := by
  obtain ⟨C, hC⟩ := sobolev_complex_W11
  refine ⟨C, fun u g hu hw hg => ?_⟩
  have h := hC (fun x => (u x : ℂ)) (fun j x => (g j x : ℂ)) hu.ofReal
    (fun j => hasWeakPartial_complex_ofReal (hw j)) (fun j => (hg j).ofReal)
  simpa only [eLpNorm_complex_ofReal hu.aestronglyMeasurable,
    eLpNorm_complex_ofReal (hg _).aestronglyMeasurable] using h

end Magnetic
