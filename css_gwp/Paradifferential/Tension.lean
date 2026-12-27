module

public import css_gwp.Paradifferential.Defs
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The tension fields

The equation (CSS) says that the Schrödinger and Ampère tension fields vanish, and the tension
fields of a configuration on heat-time × time × space, in the directions `∂_t`, `∂_j`, are those
of its restrictions to the heat-times `s`.

## Main statements

* `solvesCSS_iff_tension`: (CSS) holds iff both tension fields vanish.
* `schrTension_atS`: the tension fields at heat-time `s` are those of the slice.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `(Amp, CSS)|_{s=0} = (0, 0)`, for the restriction of `(A, φ)` to `s = 0`: the equation (CSS)
holds at `z` iff the Schrödinger and Ampère tension fields vanish at `z`. -/
theorem solvesCSS_iff_tension {lam : ℝ} {A : HConn} {φ : HPlane → ℂ} {z : HPlane} :
    SolvesCSS lam A φ z ↔
      schrTension lam A es ex φ z = 0 ∧ ∀ j, ampTension A es ex φ j z = 0 := by
  constructor
  · intro h
    refine ⟨h.schrodinger, fun j => ?_⟩
    rw [ampTension, h.ampere j, neg_add_cancel]
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j => eq_neg_of_add_eq_zero_left (h2 j)⟩

/-- The derivative of a slice `w ↦ f (s, w)` is the derivative of `f` in the direction `(0, v)`. -/
private lemma fderiv_atS {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : DSpace → F}
    {s : ℝ} {w : HPlane} (hf : DifferentiableAt ℝ f (s, w)) (v : HPlane) :
    fderiv ℝ (fun y => f (s, y)) w v = fderiv ℝ f (s, w) (0, v) := by
  have h : HasFDerivAt (fun y => f (s, y))
      ((fderiv ℝ f (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ HPlane)) w :=
    hf.hasFDerivAt.comp w (hasFDerivAt_prodMk_right s w)
  rw [h.fderiv]
  rfl

/-- At a heat-time `s`, the tension fields of `(A, φ)` in the directions `∂_t`, `∂_j` are the
tension fields of the restriction of `(A, φ)` to the heat-time `s`. -/
theorem schrTension_atS {lam : ℝ} {A : DConn} {φ : DSpace → ℂ} {Ω : Set DSpace} (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ ∞ A Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∀ z ∈ Ω, schrTension lam A dt dx φ z =
        schrTension lam (A.atS z.1) es ex (fun w => φ (z.1, w)) z.2 ∧
      ∀ j, ampTension A dt dx φ j z =
        ampTension (A.atS z.1) es ex (fun w => φ (z.1, w)) j z.2 := by
  rintro ⟨s, w⟩ hz
  dsimp only
  have hΩ' : IsOpen {y : HPlane | (s, y) ∈ Ω} := hΩ.preimage (Continuous.prodMk_right s)
  have hnhds : ∀ᶠ y in 𝓝 w, (s, y) ∈ Ω := hΩ'.mem_nhds hz
  have d : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : DSpace → F},
      ContDiffOn ℝ ∞ f Ω → ∀ y, (s, y) ∈ Ω → DifferentiableAt ℝ f (s, y) :=
    fun hf y hy => (hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  -- first covariant derivatives
  have hD : ∀ {f : DSpace → ℂ}, ContDiffOn ℝ ∞ f Ω → ∀ v y, (s, y) ∈ Ω →
      covD (A.atS s) v (fun y' => f (s, y')) y = covD A (0, v) f (s, y) := by
    intro f hf v y hy
    rw [covD_apply, covD_apply, fderiv_atS (d hf y hy)]
    rfl
  have hDD : ∀ v, covD (A.atS s) v (covD (A.atS s) v fun y => φ (s, y)) w =
      covD A (0, v) (covD A (0, v) φ) (s, w) := by
    intro v
    have he : covD (A.atS s) v (fun y => φ (s, y)) =ᶠ[𝓝 w]
        fun y => covD A (0, v) φ (s, y) := by
      filter_upwards [hnhds] with y hy using hD hφ v y hy
    rw [covD_congr_of_eventuallyEq he]
    exact hD (contDiffOn_covD hΩ hA hφ (0, v)) v w hz
  -- curvatures and their derivatives
  have hc : ∀ v u y, (s, y) ∈ Ω → curv (A.atS s) v u y = curv A (0, v) (0, u) (s, y) := by
    intro v u y hy
    have h1 : ∀ p : DSpace, ContDiffOn ℝ ∞ (fun q => A q p) Ω := fun p =>
      hA.clm_apply contDiffOn_const
    have e1 := fderiv_atS (d (h1 (0, u)) y hy) v
    have e2 := fderiv_atS (d (h1 (0, v)) y hy) u
    rw [curv_apply, curv_apply, ← e1, ← e2]
    rfl
  have hdc : ∀ v u p, fderiv ℝ (curv (A.atS s) v u) w p =
      fderiv ℝ (curv A (0, v) (0, u)) (s, w) (0, p) := by
    intro v u p
    have he : curv (A.atS s) v u =ᶠ[𝓝 w] fun y => curv A (0, v) (0, u) (s, y) := by
      filter_upwards [hnhds] with y hy using hc v u y hy
    rw [he.fderiv_eq]
    exact fderiv_atS (d (contDiffOn_curv hΩ hA _ _) w hz) p
  refine ⟨?_, fun j => ?_⟩
  · simp only [schrTension, covLap, hDD, hD hφ es w hz]
    rfl
  · simp only [ampTension, current, hc es (ex j) w hz, hdc, hD hφ _ w hz]
    rfl

end Magnetic
