module

public import css_gwp.Paradifferential.Defs
public import css_gwp.Paradifferential.SolutionFields.Basic
import css_gwp.Continuation.AffinePath.Bootstrap

/-!
# The fields of a smooth solution of (CSS), in any gauge

Section 5 of the paper. For a smooth solution `(A, φ)` of (CSS) on `[0, T]`, in any gauge, `A_x`
and `φ` are bounded with all their derivatives, and `A_t`, `∇A_x`, `𝐃φ`, `½(1 - |φ|²)` belong to
`C^∞([0, T]; H^∞)` (`IsSmoothSolution.fields_of_solution`).

The potential `A_x(0)` of the data is bounded with all its derivatives, since it is in `L⁴` and
`∇A_x(0)` is in `H^∞`. The rest follows from the gauge independent bootstrap
`IsSmoothSolution.hinfPath_sub_initial`: `A_x(t) - A_x(0)` and `φ(t) - φ(0)` belong to
`C^∞([0, T]; H^∞)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Magnetic.Iterates Magnetic.AffinePathAux Magnetic.SolutionFieldsAux

/-- The fields of a smooth solution of (CSS), in any gauge: `A_x` and `φ` are bounded with all their
derivatives in `(t, x)`; `A_t`, `∇A_x`, `𝐃φ` and `½(1 - |φ|²)` belong to `C^∞([0, T]; H^∞)`. The
derivatives are written as derivatives on the time slices, which make sense for `t ∈ [0, T]`. -/
theorem IsSmoothSolution.fields_of_solution {lam T : ℝ} (hT : 0 < T) {A : HConn} {φ : HPlane → ℂ}
    {X : ℝ → FEConfig} (h : IsSmoothSolution lam T A φ X) :
    (∀ k, CbPath T fun z => A z (ex k)) ∧ CbPath T φ ∧ HinfPath T (fun z => A z es) ∧
      (∀ j k, HinfPath T fun z : HPlane => fderiv ℝ (fun y => A (z.1, y) (ex k)) z.2 (e j)) ∧
      (∀ j, HinfPath T fun z : HPlane => covD (sliceA A z.1) (e j) (sl φ z.1) z.2) ∧
      HinfPath T (chargeField φ) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hα : HinfPath T fun z => A z es :=
    ⟨h.smooth_A.clm_apply (contDiffOn_const (c := es)), h.potential_t⟩
  have hda := h.hinfPath_potential_sderiv hT
  -- Step 1: the potential at `t = 0` is bounded with all its derivatives
  have cbA : ∀ k, CbPath T fun z : HPlane => A (0, z.2) (ex k) := by
    intro k
    have sa : Smooth T fun z => A z (ex k) := h.smooth_A.clm_apply (contDiffOn_const (c := ex k))
    have sa0 : ContDiff ℝ ∞ fun x => A (0, x) (ex k) := contDiff_slice_closed sa h0
    refine cbPath_of_bddD sa0 (bddD_of_memLp_four sa0 ?_ fun j => (hda j k).slice hT 0 h0)
    have e1 : (X 0).a k = fun x => A (0, x) (ex k) := h.slice_a 0 h0 k
    exact e1 ▸ (X 0).memLp_a k
  -- Step 2: the bootstrap for the differences with the data
  obtain ⟨hvp, hup, cbΦ, hWp⟩ := h.hinfPath_sub_initial hT cbA
  -- Step 3: conclusion
  have cbAx : ∀ k, CbPath T fun z => A z (ex k) := fun k => by
    have e1 : (fun z => A z (ex k)) =
        fun z => (A z (ex k) - A (0, z.2) (ex k)) + A (0, z.2) (ex k) := by
      funext z; ring
    rw [e1]
    exact ((hvp k).cb hT).add (cbA k)
  have cbφ : CbPath T φ := by
    have e1 : φ = fun z => (φ z - φ (0, z.2)) + φ (0, z.2) := by
      funext z; ring
    rw [e1]
    exact (hup.cb hT).add cbΦ
  refine ⟨cbAx, cbφ, hα, fun j k => (hda j k).congr fun _ _ => rfl, fun j => ?_,
    h.hinfPath_chargeField hT⟩
  refine (hWp j).congr fun z _ => ?_
  exact congrFun (iterCovD_sliceA_eq_covW A φ z.1 [j]) z.2

end Magnetic
