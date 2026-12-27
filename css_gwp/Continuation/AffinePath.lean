module

public import css_gwp.Continuation.Comparable
public import css_gwp.Picard.SmoothClass
public import css_gwp.Continuation.AffinePath.Calculus
import css_gwp.Continuation.AffinePath.Bootstrap

/-!
# Smooth solutions in DeTurck gauge are smooth affine paths

Section 4 of the paper. A smooth solution `(dtConn a, φ)` of (CSS) on `[0, T]` whose data `X 0` are
in Coulomb gauge solves (CSS-DT), and `(a, φ) ∈ (a(0), φ(0)) + C^∞([0, T]; H^∞)`
(`IsSmoothSolution.isAffinePath`).

This is the gauge independent bootstrap `IsSmoothSolution.hinfPath_sub_initial` applied to the
connection in DeTurck gauge.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace AffinePathAux

variable {T lam : ℝ} {a : Pot} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-- The path property of a smooth solution in DeTurck gauge with data in Coulomb gauge. -/
private theorem isAffinePath (hT : 0 < T) (h : IsSmoothSolution lam T (dtConn a) φ X)
    (hX : IsBackground (X 0)) (ha0 : ∀ k, (X 0).a k = fun x => a k (0, x))
    (hφ0 : (X 0).φ = fun x => φ (0, x)) : IsAffinePath T (X 0) a φ := by
  have eA : ∀ k, (fun z => dtConn a z (ex k)) = a k := fun k => funext fun z => dtConn_ex a z k
  have eA0 : ∀ k, (fun z : HPlane => dtConn a (0, z.2) (ex k)) = fun z => (X 0).a k z.2 :=
    fun k => funext fun z => by rw [dtConn_ex, ha0]
  -- the data are bounded with all their derivatives
  have cbA : ∀ k, CbPath T fun z : HPlane => dtConn a (0, z.2) (ex k) := fun k => by
    rw [eA0]
    exact cbPath_space (hX.smooth_a k) fun n => hX.bounded.1 n k
  obtain ⟨hv, hu, -⟩ := h.hinfPath_sub_initial hT cbA
  refine ⟨fun k => (hv k).congr fun z _ => ?_, hu.congr fun z _ => ?_⟩
  · rw [dtConn_ex, dtConn_ex, ha0]
  · rw [hφ0]

end AffinePathAux

/-- Smooth solutions in DeTurck gauge with data in Coulomb gauge are smooth affine paths, with the
data as background. -/
theorem IsSmoothSolution.isAffinePath {lam T : ℝ} (hT : 0 < T) {a : Pot} {φ : HPlane → ℂ}
    {X : ℝ → FEConfig} (h : IsSmoothSolution lam T (dtConn a) φ X) (hC : (X 0).IsCoulomb) :
    IsBackground (X 0) ∧ IsAffinePath T (X 0) a φ ∧ ∀ z ∈ slab T, SolvesCSSDT lam a φ z := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have sa : ∀ k, ContDiffOn ℝ ∞ (a k) (Icc 0 T ×ˢ univ) := fun k =>
    (h.smooth_A.clm_apply (contDiffOn_const (c := ex k))).congr
      fun z _ => (dtConn_ex a z k).symm
  have ha0 : ∀ k, (X 0).a k = fun x => a k (0, x) := fun k => by
    rw [h.slice_a 0 h0 k]
    exact funext fun x => dtConn_ex a (0, x) k
  have hφ0 : (X 0).φ = fun x => φ (0, x) := h.slice_φ 0 h0
  have hback : IsBackground (X 0) := by
    refine ⟨h.smooth_slice 0 h0, hC, fun k => ?_, ?_⟩
    · rw [ha0 k]
      exact contDiff_slice_closed (sa k) h0
    · rw [hφ0]
      exact contDiff_slice_closed h.smooth_φ h0
  have hslab := slab_subset_closed T
  exact ⟨hback, AffinePathAux.isAffinePath hT h hback ha0 hφ0,
    (css_deturck_iff (isOpen_slab_path T)
      (fun k => ((sa k).mono hslab).of_le (WithTop.coe_le_coe.2 le_top))
      ((h.smooth_φ.mono hslab).of_le (WithTop.coe_le_coe.2 le_top))).1 h.eq⟩

end Magnetic
